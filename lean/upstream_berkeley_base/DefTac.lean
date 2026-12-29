import Def
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Intro
import Lean.Meta.Tactic.Assumption
import Lean.Meta.Tactic.Unfold

/-! Syntax-directed elaboration for definability goals. The closure rule
for an operation named `c` is named `c_df`. All generated terms go
through the kernel. -/
set_option autoImplicit false
open Lean Meta Elab Tactic
namespace Bk

private def arities : List (Name × Nat) :=
  [(``T₁, 3),(``T₂, 5),(``T₃, 7),(``D₁, 3),(``D₂, 5),(``D₃, 7)]

private def dfName (body : Expr) : MetaM (Option Name) := do
  if body.isForall then
    return some (if ← isProp body.bindingDomain! then ``DP.imp else ``DP.all)
  let .const c _ := body.getAppFn | return none
  let rule := match c with
    | ``Membership.mem => ``DP.mem
    | ``Eq => ``DP.eq
    | ``Ne => ``DT.ne
    | ``HasSubset.Subset => ``DT.sub
    | ``Not => ``DP.neg
    | ``And => ``DP.and
    | ``Or => ``DP.or
    | ``Iff => ``DP.iff
    | ``Exists => ``DP.ex
    | _ => c.appendAfter "_df"
  if (← getEnv).contains rule then return some rule
  return none

private def dfLocal (g : MVarId) : MetaM (Option (List MVarId)) := do
  let lctx ← getLCtx
  for l in lctx do
    if l.isImplementationDetail then continue
    if arities.any fun u => l.type.isAppOf u.1 then
      try return some (← g.apply l.toExpr) catch _ => pure ()
  return none

private def dfStep (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  for (c,n) in arities do
    if target.isAppOf c then return [(← g.introN n).2]
  let dt := target.isAppOf ``DT
  unless dt || target.isAppOf ``DP do
    throwError "Expected a definability goal, got {target}"
  let f := target.appArg!
  let Γ := target.appFn!.appArg!.consumeMData
  let (rule,constantTerm,bodyTag,projection) ←
    withLocalDeclD `i (← mkAppM ``Ctx.I #[Γ]) fun i => do
      let body ← Core.betaReduce (mkApp f i)
      let body := body.consumeMData
      return (← dfName body, !body.containsFVar i.fvarId!,
         body.getAppFn.constName?.getD Name.anonymous, body.isAppOf ``Prod.snd)
  if dt && constantTerm then return ← g.apply (mkConst ``DT.par)
  if let some r := rule then return ← g.apply (mkConst r)
  if dt && projection then
    try return ← g.apply (mkConst ``DT.last) catch _ => pure ()
  try g.assumption; return [] catch _ => pure ()
  if let some gs ← dfLocal g then return gs
  if Γ.isAppOf ``Ctx.more then
    let γ := Γ.appArg!
    let v := Γ.appFn!.appArg!
    let zf ← synthInstance (mkApp (mkConst ``ZF) v)
    let emp := mkApp2 (mkConst ``ZF.empty) v zf
    let f' ← withLocalDeclD `j (← mkAppM ``Ctx.I #[γ]) fun j => do
      let b ← mkAppM ``Prod.mk #[j,emp]
      mkLambdaFVars #[j] (← Core.betaReduce (mkApp f b))
    try return ← g.apply (mkApp4 (mkConst (if dt then ``DT.old else ``DP.old)) v zf γ f')
    catch _ => pure ()
  if !bodyTag.isAnonymous && bodyTag.getRoot == `Bk then
    try return [← Lean.Meta.unfoldTarget g bodyTag] catch _ => pure ()
  throwError "No definability rule ({repr bodyTag}) for {target}"

private partial def dfSolve (g : MVarId) : MetaM Unit := do
  unless ← g.isAssigned do
    let gs ← dfStep g
    for h in gs do dfSolve h

elab "definable" : tactic => liftMetaTactic fun g => do
  dfSolve g
  return []

end Bk
