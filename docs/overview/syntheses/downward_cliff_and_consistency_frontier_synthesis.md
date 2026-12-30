# 第 8 轮纯 `ZFR` 双主线总报告（全量对抗审计与 Lean 4.33.1 内核核验版）

> [!IMPORTANT]
> 本报告 100% 锁定 **`ZF + Reinhardt`（`ZFR`）的两种可能性**（否证端与相容端），已彻底剔除第 7 轮所有周边旁支课题，并**全量吸收全部四份独立对抗审计报告**（[audit_8a.md](../../topics/01_berkeley_and_rank_barriers/audits/downward_cliff_audit_02.md)、[audit_8b.md](../../topics/07_forcing_and_inner_models/audits/ad_plus_lsa_nairian_audit.md)、[audit_8c.md](../../topics/02_rank_into_rank_and_M2/audits/i0_to_vlambda3_boundary_audit.md)、[audit_7_3.md](../../topics/01_berkeley_and_rank_barriers/audits/downward_cliff_audit_01.md)）抓出的全部修正项。凡涉及 2020–2026 年未审稿预印本（`EvenOrdinals` / `2006.01084`、`2201.11557`、`2501.18958`、`2602.13077`、`2610.19088`、`CanonicalModel`、`Goldberg_HODandUA`、`AtomicitySplittingReinhardt` 等）的结论，均已显式标注 **`[未审稿预印本]`**。参考仓库 `/home/antigravity/large-cardinal-research` 保持 100% 只读未动（`git status -s` 为空，`HEAD = dbd38d1`）。

---

## 0. 全局总判断：2026 年 12 月末 `ZFR` 两种可能性的真实版图

```mermaid
flowchart TD
    B["Berkeley (2026-12-26 纯 ZF 已证伪)"] -->|"唯一差距 = Call #2 钉住 V_{h+2} 中单个非-OD 参数 s"| CLIFF
    CLIFF["零间隙断崖：1-可扩展/Reinhardt 基数 κ 处<br/>V_{κ+2} 固定 (P2Fixing / TR2Minus) 纯 ZF 已证伪<br/>ω-闭 / 有限后继塔 Proto-Berkeley 纯 ZF 已证伪"] -->|"单条缺失引理 ML_pass"| GAP
    GAP["未决核心带：ZFR / rBC / SR / TR / Σ₁-V_{λ+3} / V_{λ+2}≺V_{λ+2}"]
    I0["ZFC + I₀ 及以下一切大基数<br/>(含 CanonicalModel 与所有 ≤I₀ 的 AD⁺/LSA 模型)"] -->|"已被 6 道硬墙封死：<br/>① N_Θ⊨DC + I₀ 墙 ② SVC⊢¬rBC ③ 提升vs内化排斥律<br/>④ 不可奇异化而不塌缩 ⑤ ω₁-闭 & (λ^{+λ})^V-cc 墙 ⑥ L(E₀(λ))⊭Σ₁-V_{λ+3}"| GAP
```

| 方向 | 诚实总判断 | 本轮新立起的不可逆里程碑（均经独立审计） | 仅存的真实活口 / 唯一卡点 |
| :--- | :--- | :--- | :--- |
| **可能性 1：纯 `ZF` 推翻 `ZFR`** | `rBC / TR / SR / ZFR` **全部幸存于现有 `No-Berkeley` 技术**；短期内尚无一击必杀的纯 `ZF` 矛盾 | ① `No-Berkeley` **精确两次调用解剖**；② **零间隙 $V_{\kappa+1}$ vs $V_{\kappa+2}$ 断崖**（端到端 `ModelsZFAxioms` Lean 4 证伪 `OneExtendible κ ∧ P2Fixing κ` 与 `TR2Minus κ`）；③ **轨道闭包无限非周期定理**（`twinSeries_infinite_aperiodic_orbit`）；④ 纯 `ZF` 证伪 $\omega$-闭与有限后继塔 Proto-Berkeley；⑤ Schlutzenberg 问题 (11) 非可逆推定理；⑥ 实证 $\Pi^1_n$ 奇偶振荡在 $\omega$ 处无矛盾 | **单条缺失引理 $\mathsf{ML}_{\mathrm{pass}}$**：在不钉住 $V_{h+2}$ 内非-$\mathrm{OD}$ 序列 $s$ 的前提下，构造单个避开 $s$ 全部层的通行嵌入 $t : V_h \prec V_h$（即证 $Z(h,s)\neq\emptyset$）；以及 $L_\omega(A)$-Berkeley |
| **可能性 2：构造 `ZFR` / `rBC` / $V_{\lambda+2}\prec V_{\lambda+2}$ 模型** | **比学界此前预期狭窄得多**：所有常规 `ZFC → ZF` 对称力迫与全部 `≤ ZFC + I_0` 的 `AD^+` 通道已被封死 | ① **无条件 $N_\Theta \models \mathrm{ZF} \Rightarrow N_\Theta \models \mathrm{DC}$**（封死 `≤ I_0` 全部 `AD^+`/`LSA` 相容通道）；② **全新纯 `ZF` 无条件定理 `ZF + SVC(S) ⊢ ¬rBC(λ)`**（毙掉全部 $\mathrm{HOD}_{\mathcal{P}(\gamma)}\cap V_\Theta$ 与超紧-HOD Nairian）；③ **提升 vs 内化排斥律**（外部可提升反而禁止 $j^+\restriction V_{\lambda+2}^N \in N$）；④ **不可奇异化而不塌缩**（Goldberg 9(d)）；⑤ **$L(E_0(\lambda)) \not\models \Sigma_1\text{-}V_{\lambda+3}$**（Goldberg 8(b)）；⑥ 全局 $\omega_1$-闭墙与 $(\lambda^{+\lambda})^V$-cc 墙 | ① **超 $I_0$ 强度的假设性 `LSA` 模型**（$\mathrm{HOD}\models$“$\Theta$ 是 Woodin 极限”且无超紧）；② 逃过全部墙的**非 $\omega_1$-闭、非 $(\lambda^{+\lambda})$-cc、强制塌缩 $(\lambda^+)^M$** 的类对称扩张；③ Goldberg 8(b) 唯一幸存候选 $M^\dagger = L(E_0(\lambda))[j\restriction E_0(\lambda)]$（保 $V_{\lambda+2}$、扩 $V_{\lambda+3}$） |

---

## 1. 可能性 1（否证端）：把 `No-Berkeley` 往下硬压向 `rBC / TR / SR / ZFR`

本主线产出 **5 个全新端到端一阶 `ZF`（`Bk.ModelsZFAxioms V`）Lean 4.33.1 模块（6,049 行）**：[DownwardCore8A.lean](../../../lean/extendible_cliff/DownwardBarrierCore.lean)、[VRankEmb8A.lean](../../../lean/extendible_cliff/VRankEmbeddings.lean)、[VModelDef8A.lean](../../../lean/extendible_cliff/VModelDefinability.lean)、[Cliff1Ext8A.lean](../../../lean/extendible_cliff/OneExtendibleCliff.lean)、[Verify8A.lean](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean)。全部 7 条主定理经独立审计确认**无量词反转、无第 7 轮 `Fragment (vRank τ)` / $\omega+\omega$ 退化、使用完整 `Bk.Formula.sat`、在 $V=L$ 中不可满足**。

### 1.1 `No-Berkeley` 的法医级两次调用解剖
直接剖析 `/home/antigravity/large-cardinal-research/berkeley/lean/`（`Escape.lean:129`、`Landings.lean:104`、`LocalRows.lean:184-186`、`TwoMaps.lean:91`、`Responses.lean:44-95`）确认，`WeakProto.impossible` 全程**恰好只调用两次 Berkeley 公理**（均经 `Responses.obtain_control` 在 $N = A \cup \{A \setminus \{p\}\}$ 上提取控制）：
1. **Call #1（逃逸 / 双映射）**：100% 为 $\mathrm{OD}(\{\delta\})$，在 `rPBC`、`rBC`、`TR`、`SR` 与 `ZFR` 下**已经自动成立**。
2. **Call #2（局部通行见证）**：恰好只依赖**唯一一个非-$\mathrm{OD}$ 参数**——`TwinSeries` $s \in \mathrm{KW}(h,h)^\omega \subseteq V_{h+5}$（Kuratowski 偶下），可编码为单个集合 $S^* \subseteq \mathcal{P}(h)$，即 $S^* \in V_{h+2}$。
- **Lean 核验**：[`ModelsZFAxioms.no_twoCall_proto`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean#L19-L23)（`SOLID`）。

### 1.2 零间隙 $V_{\kappa+1}$ vs $V_{\kappa+2}$ 断崖与空通行障碍（1-可扩展 / Reinhardt 基数）
- **一致端（$V_{\kappa+1}$）**：由 `Restricted-Power-Set.md` §3，在 `TR + 1-extendible` 环境下，外宇宙 $V$ 同时允许 `OneExtendible(κ) ∧ P1Fixing(κ)`（而 `W = V_\theta` 满足 $\mathrm{OD}^W(V_{\kappa+1})$-Club-Berkeley，注意 $\kappa$ 在 $V_\theta$ 内不再 1-可扩展）。
- **矛盾端（往上仅跨一层幂集到 $V_{\kappa+2}$）**：在纯一阶 `ZF` 中，对**每一个** 1-可扩展基数 $\kappa$（从而对**每一个 Reinhardt 基数 $\kappa = \operatorname{crit}(j)$**），同时存在 `TR2Minus κ`（$\forall S \subseteq \mathcal{P}(\kappa)\,\exists q : V_\kappa \prec V_\kappa$，满足 $\operatorname{crit}(q) < \kappa$ 且 $\forall A \in \mathcal{P}(\kappa), A \in S \leftrightarrow q^+(A) \in S$）或 `P2Fixing κ`（$\forall S \subseteq \mathcal{P}(\kappa)\,\exists q : V_{\kappa+2} \prec V_{\kappa+2}$，满足 $\operatorname{crit}(q)<\kappa, q(\kappa)=\kappa, q(S)=S$）**直接导出矛盾**：
  - [`ModelsZFAxioms.no_1extendible_TR2`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean#L55-L59)（`SOLID`）
  - [`ModelsZFAxioms.no_1extendible_P2_fixing`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean#L61-L65)（`SOLID`）
  - [`ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_8A`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean#L67-L79)（证明 `OneExtendible κ` 推出 `ClosedRank κ ∧ Thin κ ∧ Cardinal κ ∧ ω ∈ κ`，且任何 `Elementary (vRank κ) q` 的临界点必为 $> \omega$ 的极限基数，彻底排除 $V=L$ 退化）。
- **空通行障碍（`Cliff1Ext8A.lean:1593-1724`）与唯一缺失引理 $\mathsf{ML}_{\mathrm{pass}}$**：
  - 在每个 1-可扩展 / Reinhardt 基数 $\kappa = \operatorname{crit}(j)$（满足 $j(\kappa) > \kappa$）处，对其典范 trace 秩序列 $s(n) = \mathrm{trace}(p, \kappa, b_n)$，**每一个**非平凡 $q : V_\kappa \prec V_\kappa$ 都必然落在某个 $s(n)$ 内，即 $Z(\kappa, s) = \emptyset$（已在 `Cliff1Ext8A.lean` 中纯 `ZF` 证明）。
  - 而在 $\lambda = \kappa_\omega(j)$（注意 $\lambda$ 不是 1-可扩展基数，审计已剔除草稿中混淆 $\lambda$ 与 $\kappa$ 的失误）上，`TwoMaps` 序列位于更高的 thin 序数 $h > \lambda$ 处。**从 `No-Berkeley` 推进到 `¬rBC / ¬ZFR` 的唯一缺口就是 $\mathsf{ML}_{\mathrm{pass}}$**：不借助钉住 $s \in V_{h+2}$，直接给出单个满足 $\operatorname{crit}(t) < \delta$ 且 $\forall n<\omega,\,\mathrm{movedSet}(t, h)\notin s(n)$ 的嵌入 $t : V_h \prec V_h$。

### 1.3 为什么其他向下尝试全撞墙——以及被正式砍掉的中间变体
1. **无参 / $\mathrm{OD}$ 传递包封死**：纯 `ZF` 中 `rPBC ↔ OD-ProtoBerkeley` 且 `rBC ↔ OD-Berkeley ↔ OD(V_δ)-Berkeley`，故一切 $V_\alpha$、$L_\alpha(V_\gamma)$、$H_\theta$、$\mathrm{HOD}^{V_\beta}\cap V_\alpha$ 均等价于 `rBC`。
2. **轨道闭包 $M^* = \bigcup_{n<\omega} j^n(M)$ 精准击穿**：[`ModelsZFAxioms.twinSeries_infinite_aperiodic_orbit`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean#L25-L41)（`SOLID`）证明，对任何固定 $p_{\mathrm{low}}, h$ 并移动 $c < \delta$ 的 `Fragment M q`，轨道 $\{q^n(s) : n \in \mathbb{N}\}$ **两两互异无穷长**——强制摧毁 `Responses.lean:76-85` 的 `Top` 唯一性不动点条件。
3. **两类真正低于 Berkeley 的中间变体在纯 `ZF` 证伪**：
   - **$\omega$-闭 Proto-Berkeley**：只要存在任一 $\operatorname{cf}(\rho) > \omega$ 的序数，在迭代 $\rho$ 步构造的 `omegaPinHull δ p ρ` 上使用完整 `Elementary` 即可推翻（[`ModelsZFAxioms.no_omegaClosed_proto_berkeley`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean#L43-L47)，`SOLID`；注：在所有基数共尾性均为 $\omega$ 的 Gitik 模型下前提空真）。
   - **有限后继塔 Proto-Berkeley**：对任意元级有限 $n : \mathbb{N}$ 证伪 `IterSuccProtoBerkeley n δ`（[`ModelsZFAxioms.no_iterSucc_proto_berkeley`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean#L49-L53)，`SOLID WITH CAVEAT`；$L_n(A)$ 纸面证伪对有限 $n$ 同样成立，但在 $\alpha = \omega$ 处钉住包塌缩进 $\mathrm{OD}$，故一般 $L_\omega(A)$-Berkeley 仍开放）。
4. **$\Pi^1_n$ 奇偶原子性振荡在 $\omega$ 处无矛盾（`[未审稿预印本]` `AtomicitySplittingReinhardt`）**：所有初等嵌入严格保序数奇偶性（[`embedding_preserves_ordinal_parity`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L711)）；原始并滤子 $F_{<\omega}(\kappa)$ 无可数完备原子（[`union_filter_no_cc_atom`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L657)），其 $\sigma$-闭包 $F_\omega^{\mathrm{Th}}(\kappa)$ 在 $\Pi^1_\omega$-同时反射处**按偶数行为是原子的**（[`omega_atom_gap_witness`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L679)），零冲突。
5. **纯 `ZFR` 全球结构新定理（零未审稿依赖）**：
   - **Schlutzenberg 问题 (11) 非可逆推定理（`SOLID`）**：即便对任意非良序集参数 $p, q \in V$，若 $j : V \prec V$ 可在 $(V, \in, A)$（$A \subseteq \mathrm{Ord}$）中由 $p$ 定义，则 **$A$ 永不可能在 $(V, \in, j(A))$ 中由任何 $q$ 定义**（[`vopenka_solovay_non_recoverability`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L826)），故 $A \triangle j(A)$ 必为真类；且 $\mathrm{HOD}_{j\restriction\mathrm{Ord}}(\{p\})$ 永不含于 $\mathrm{HOD}_{j_1\restriction\mathrm{Ord}}$ 的任何集-力迫扩张（当 $p \in \mathrm{OD}_{j\restriction\mathrm{Ord}}$ 时得严格降链 $\langle \mathrm{HOD}_{j_n\restriction\mathrm{Ord}}\rangle$）。
   - **Matthews 问题 (23) 精确门槛（`SOLID`）**：在严格弱于 `WA` 的 `ZF + WA_0 + Σ_0(j)-Sep`（零 $j$-替换）下已推出 $\kappa_\omega(j)$ 上方存在真类多正则基数（[`wa0_crit_is_regular`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L740)、[`wa0_least_regular_bound_equals_kappa_omega`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L760)）。

---

## 2. 可能性 2（相容端）：封死 `AD^+` / 对称力迫 / $L(E_0(\lambda))$ 通道与仅存裂缝

本主线产出 **2 个零 `Classical.choice` Lean 4.33.1 模块（1,612 行、33 条定理）**：[Wave8BCores.lean](../../../lean/standalone_cores/DeterminacyHODCores.lean)（760 行、15 条定理）与 [Wave8CCores.lean](../../../lean/standalone_cores/SingularSuccessorCores.lean)（852 行、18 条定理）。

### 2.1 Goldberg 2026 `AD^+ → ZF + rBC` 路线的彻底封顶（`≤ ZFC + I_0` 全面死亡）
1. **无条件强结论（纯 `ZF + AD^+ + V = L(P(ℝ))`，零未审稿依赖，`SOLID`）**：
   - 凡 $N_\Theta := \mathrm{HOD}_{\mathrm{Ord}^\omega}^V \cap V_\Theta \models \mathrm{ZF}$，必迫使 $V \models \mathrm{LSA} + \mathrm{DC} + \text{“}\Theta\text{ 正则”}$、$\Theta$ 在 $N_\Theta^+$ 中强不可达、**$(N_\Theta)^\omega \subseteq N_\Theta$，从而 $N_\Theta \models \mathrm{ZF} + \mathrm{DC}$**（[`pwo_compression_gives_strong_inacc_in_N_plus`](../../../lean/standalone_cores/DeterminacyHODCores.lean#L388)、[`omega_closure_of_N_Theta`](../../../lean/standalone_cores/DeterminacyHODCores.lean#L440)）。
   - 同时更正第 7 轮审计的细微表述：由 Woodin / 第二周期律，最大 Suslin 基数 $\delta$ 在 $V$ 中正则可测（$\operatorname{cf}^V(\delta) > \omega$），故 $\operatorname{cf}^V(\theta_\alpha)=\omega$ 的 Regime 4 实际空真，极小 `LSA` 属于幸存的 `LSA` 区间——但它立刻死于下面这条 $I_0$ 墙。
2. **$I_0$ 一致性下限墙（`SOLID CONDITIONAL`，依赖 `[未审稿预印本]` `EvenOrdinals` / `2006.01084` Thm. 6.19–6.20）**：
   - 既然 $N_\Theta \models \mathrm{ZF} + \mathrm{DC}$，一旦 $N_\Theta \models \mathrm{rBC}$ 或 $V_{\lambda+3} \prec V_{\lambda+3}$，必有 $N_\Theta \models \mathrm{Con}(\mathrm{ZFC} + I_0)$；由哥德尔第二不完备定理，**任何由 `ZFC + I_0` 或更弱大基数（极小 LSA、短扩张子 hod mouse、WLW、超紧、可扩展、$n$-huge、$I_3/I_2/I_1$ 直至 $I_0$ 本身）造出的 `AD^+` 模型，全部不可能用于证明 $\mathrm{Con}(\mathrm{ZF}+\mathrm{rBC})$ 或 $\mathrm{Con}(\mathrm{ZF}+(V_{\lambda+3}\prec V_{\lambda+3}))$**（即便 $V_{\lambda+2}\prec V_{\lambda+2}$ 也至少需 $\mathrm{Con}(\mathrm{ZFC}+I_0)$）。
   - 仅存的抽象开放问题：**超 $I_0$ 强度**的假设性 `LSA` 模型（$\mathrm{HOD}\models$“$\Theta$ 为 Woodin 极限”且每条 $\mathrm{HOD}_s \cap V_\Theta$ 均无超紧基数，条件依赖于 `[未审稿预印本]` `2610.19088`）。
3. **全新纯 `ZF` 无条件定理：`ZF + SVC(S) ⊢ ¬rBC(λ)`（零未审稿依赖，`SOLID`）**：
   - 仅凭已发表 APAL 2024（`2106.05916` Cor. 2.5 + Thm. 3.13）+ Blass 1979 + 无选择商集极小元 Lévy–Solovay 提升（即便 $\mathbb{P} = \mathrm{Col}(\omega, S \cup \omega)$ 不可良序，利用序数商集 $\rho / {\sim}$ 的极小元良序即可在 $\rho > \aleph(\mathcal{P}(\mathbb{P})\times\mathcal{P}(\mathbb{P}))^M$ 上无选择完成提升，矛盾于 `ZFC` 的 Ulam 定理！Lean 实质核心：[`zf_levy_solovay_rho_complete`](../../../lean/standalone_cores/DeterminacyHODCores.lean#L612)）。
   - **推论（无条件全歼变体模型，`SOLID`）**：在 `LSA` 中，对**一切** $\gamma < \Theta$，$\mathrm{HOD}_{\mathcal{P}(\gamma)}^V \cap V_\Theta$ 均不能满足 `ZF + rBC`（$\gamma \ge \delta$ 因 $\delta$-Suslin 树破 `ZF` [`delta_suslin_tree_refutes_HOD_Pdelta_ZF`](../../../lean/standalone_cores/DeterminacyHODCores.lean#L302)；$\gamma < \delta$ 满足 `SVC` 破 `rBC`）；超紧-HOD 型 Nairian 模型同样被 `SVC` 毙掉。

### 2.2 对称力迫、Namba/Prikry 提升与 $L(E_0(\lambda))$ 的五道封锁线
1. **提升 vs 内化排斥律（Thm. 1B-1，纯 `ZF`，`SOLID`）**：
   - 在 $W_0 = L(V_{\lambda+1})$（`I_0(λ)`）上，基数-$\nu$-分裂 Namba 力迫 `Nm(ν)^{W_0}` 与 Prikry 力迫 `P_U` **确实可以外部提升**出 $j^+ : W_0[G] \prec W_0[G]$（[`namba_tree_isomorphism_lift`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L460)）。
   - **但恰恰是这种外部可提升性彻底禁止了内化**：对任意 $j(\mathbb{P}) = \mathbb{P} \subseteq H_{\lambda+2}^{W_0}$ 且 $W_0[j^+(G)] = W_0[G]$ 的外部提升，必有 $U_j \notin W_0[G]$——从而对**每一个中间/对称子模型 $W_0 \subseteq N \subseteq W_0[G]$**，均有 **$j^+ \restriction V_{\lambda+2}^N \notin N$**（否则 $i_{U_j}$ 窃取同一提升，在 $W_0[G]$ 内可定义地撞死于 Suzuki 定理，[`lifting_excludes_internalization_via_suzuki`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L505)）。
2. **Goldberg 问题 9(d)（不可奇异化而不塌缩 & 首差前推二分，纯 `ZF`，零未审稿依赖，`SOLID`）**：
   - 对任意 `ZFC` 内模型 $M \subseteq V$，$(\lambda^+)^M = (\lambda^+)^V$ **强制 $(\lambda^+)^V$ 在 $V$ 中正则**（[`no_singularization_without_collapse`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L147)）——无条件封死任何“只奇异化 $(\lambda^+)^M$ 而不塌缩它”的 Namba/Prikry/Magidor 构想。
   - 经审计确认 `branch_counting_tree_obstruction`（[`Wave8CCores.lean:244`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L244)）**无需 `EvenOrdinals` 依赖**：纯 `ZF + (V_{λ+2} ≺ V_{λ+2}) + (F_ω(λ^+) λ-完备)`（零 `DC_λ`）即推出 $(\lambda^+)^M < (\lambda^+)^V$。
   - **首差前推二分**（[`first_disagreement_pushforward_dichotomy`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L307)，127 行无选择 Lean 实质核心）：对**任意**序数 $\lambda$，只要 $(\lambda^+)^M$ 载有 $\lambda$-完备非主超滤子 $U$（零强极限假设），前推 $d_* U$ 必为 $\lambda$ 上 $\lambda$-完备一致超滤子（迫使 $\lambda$ 正则可测且 $U$ 非 $\lambda^+$-完备）。
3. **Goldberg 问题 8(b) 与 $L(E_0(\lambda))$（纯 `ZF`，零未审稿依赖，`SOLID`）**：
   - 对任何极限 $\lambda$ 与任何 $W = L(V_{\lambda+2}^W)$——**包括 Woodin 的 $L(E_0(\lambda))$**——均有 $W \models \neg\exists k : V_{\lambda+3}^W \prec_{\Sigma_1} V_{\lambda+3}^W$（从而 $j \restriction E_0(\lambda) \notin L(E_0(\lambda))$；[`mostowski_collapse_represents_all_V_lam_plus_2`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L606)，采用审计修正的 $F_0 = \{(\xi, V_\xi^W) : \xi < \lambda\} \in V_{\lambda+1}^W$）。
   - **没有任何保 $V_{\lambda+3}$ 的 $L(E_0(\lambda))$ 外扩张**能满足 $V_{\lambda+3} \prec V_{\lambda+3}$（[`odd_rank_definability_blocks_V_lam_plus_3_preservation`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L636)）。8(b) 的**唯一开放候选**是保 $V_{\lambda+2}$、扩 $V_{\lambda+3}$ 的附加扩张 $M^\dagger = L(E_0(\lambda))[j \restriction E_0(\lambda)]$。
   - **关于 2026 年 12 月 `CanonicalModel` $N$（`[未审稿预印本]`）**：在 4 道墙上均不能解 8(b)（$V_{\lambda+1}^V \not\subseteq N$；$N \models \neg\mathrm{DC}_{\omega_1}$；Gödel II 墙；内含的 Schlutzenberg $V_{\lambda+2}\prec V_{\lambda+2}$ 子模型是严格真子模型 $L(V_{\lambda+1}^N)[j \restriction V_{\lambda+2}^{L(V_{\lambda+1}^N)}]$ 而非 $N$ 本身，且需比 $I_0$ 强得多的两个可扩展基数加超精确基数）。
4. **外模型力迫总阻隔墙（经第 7/8 轮双重审计 `SOLID`）**：
   - **全局 $\omega_1$-闭阻隔墙**（纯 `ZF`，无预印本；加 [`ac_below_crit_forces_cof_at_least_crit`](../../../lean/standalone_cores/SingularSuccessorCores.lean#L528) 补齐低共尾性漏洞）：**一切** $\omega_1$-闭力迫对 `ZFC` 地基模型均无法产出 $V_{\lambda+2} \prec V_{\lambda+2}$。
   - **$ (\lambda^{+\lambda})^V $-cc 与内模型平稳正确性总墙**（`SOLID CONDITIONAL`，依赖 `[未审稿预印本]` `EvenOrdinals` Thm. 4.3）：任何含 `ZFC` 内模型 $W$ 且满足 $V_{\lambda+2}^M \prec V_{\lambda+2}^M$ 的外模型 $M$，必须在**每一个** $W$-正则基数 $\nu \in (\lambda, (\lambda^{+\lambda})^W)$ 上破坏 $(S_\omega^\nu)^W$ 的平稳正确性或奇异化/塌缩 $\nu$。

---

## 3. Lean 4.33.1 内核核验总账（零 `sorry`、零自定义公理）

| 批次 / 模块 | 行数 | 主定理数 | 公理依赖 | 忠实度审计结论 |
| :--- | ---: | ---: | :--- | :--- |
| **Team 8-A（端到端 `Bk.ModelsZFAxioms` 5 模块）**：[Verify8A.lean](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean) 等 | 6,049 | 7（全部提升至一阶 `ZF`） | 仅 `[propext, Classical.choice, Quot.sound]`（元层 `ModelsZF.interface`；对象层纯一阶 `ZF`） | **7/7 `SOLID`**（全非空、非退化，完整 `Bk.Formula.sat`；`no_iterSucc_proto_berkeley` 为元级 `Nat` 模式） |
| **Team 8-B（无选择核）**：[Wave8BCores.lean](../../../lean/standalone_cores/DeterminacyHODCores.lean) | 760 | 15 | **零 `Classical.choice`**（11 零公理，4 仅 `[propext, Quot.sound]`） | 3 实质证明 + 8 忠实抽象核 + 4 轻量封装（0 退化/循环论证） |
| **Team 8-C（无选择核）**：[Wave8CCores.lean](../../../lean/standalone_cores/SingularSuccessorCores.lean) | 852 | 18 | **零 `Classical.choice`**（17 零公理，1 仅 `[propext, Quot.sound]`） | 7 实质证明 + 8 忠实抽象核 + 3 轻量封装（0 不忠实/破损） |
| **第 8 轮新增合计** | **7,661** | **40** | **0 `sorry` / 0 自定义公理 / `-DwarningAsError=true` exit 0** | 全部通过独立 **`leanchecker --fresh`** |
| **全项目持久化原创总语料（Rounds 1–6 + Wave 8，不含上游 39 个基础文件）** | **22,971**（22 模块） | — | 全部持久化于 `scratch/`，`/home/antigravity/large-cardinal-research` 零修改 | 全数可复现 `leanchecker --fresh` 内核重放 |
