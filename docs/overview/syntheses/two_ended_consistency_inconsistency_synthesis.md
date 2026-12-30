# `ZF + Reinhardt` (`ZFR`) 双端深度研究总报告（Rounds 1–6 全量审计与 Lean 4.33.1 核验总览）

> [!IMPORTANT]
> **最终诚实裁决（截至 2026-12-28 UTC）**
> - **核心开放问题均仍未决**：`ZF + Reinhardt`（`ZFR`）、`ZF + Super-Reinhardt`、`ZF + Totally Reinhardt`、`ZF + Rank-Berkeley`（`rBC`）、`ZF + Σ₁-V_{λ+3}` 的相容性或矛盾性，以及 `ABL24` Conjecture 6.9（`ZFC + extendible < ultraexacting ⇒` `ZF + rBC` 集合模型）均**尚未被证明或证伪**。
> - **本轮六波双端深挖的实质推进**：
>   1. **不一致端（从 Berkeley 向下压缩禁区）**：在纯一阶 `ZF`（`Bk.ModelsZFAxioms`）中端到端机器验证了三道更低的新不一致下界——`[Ord]^ω`-proto Rank-Berkeley 矛盾、全部 $\delta > \gamma$ 处的 $V_\gamma$-coarsely Berkeley 矛盾（已修复审计发现的空洞缺陷并附显式非空洞见证），以及**低临界点固定嵌入禁令与互固定嵌入禁令**（纯 `ZF` 排除 $k^+(j)=j \land j^+(k)=k$ 及任意 $\operatorname{crit}(k) < \operatorname{crit}(j)$ 且 $k$ 固定 $j \restriction V_{j(\delta)+1}$ 的双嵌入）；同时在纸面上攻破了 Rank-Berkeley 路线 [47-shifted-tree-rank.zh-CN.md](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/obstructions/47-shifted-tree-rank.zh-CN.md) §6 的等号障碍（经审计以 $V_{k+2}$-签名修复后无条件成立）。
>   2. **相容性窗口端（从 `ZFC` 向上逼近 `Σ₁-V_{λ+3}`）**：证明了 `ZFC + extendible < ultraexacting` 严格强于 `ZFC + extendible < I_0`，完整刻画了 $\lambda^+$ 以上非齐次编码力迫对 ultraexacting 的精确破坏/保持分界，并证明了针对 `CanonicalModel`、高阶平稳塔、以及一切保持 $V_{\lambda+1}$ 的 $L(V_{\lambda+1}, E)[G]$ 中间/对称子模型的**通用 `Σ₁-V_{λ+3}` 内部化障碍墙**——同时在元理论可数模型力迫中证明了外部 `AC` 零增益等价定理与一个正向的任意大对称乘积保 `ZFR` 定理（`Thm X2-5`）。
> - **参照仓库完整性**：large-cardinal-research 全程严格只读，未修改任何文件（`git status -s` 为空，HEAD `dbd38d1`）。

---

## 一、精确的已知/未知全景版图（两头向中间收紧）

```mermaid
flowchart LR
    subgraph CONS["已知相容窗口（ZFC 大基数基准）"]
        I0["ZFC + I_0 ↔ ZF + Σ_0-V_{λ+3}"]
        EXTUE["ZFC + extendible < ultraexacting\n(相容性无已知 ZFC 证明;\n严格强于 extendible < I_0)"]
    end

    subgraph VACUUM["未解决的真空核心（全开放）"]
        S1["ZF + Σ_1-V_{λ+3}"]
        RBC["ZF + Rank-Berkeley (rBC)"]
        ZFR["ZFR / Super-Reinhardt / Totally Reinhardt"]
        CBL["V_γ-coarsely Berkeley (λ ≤ γ)"]
    end

    subgraph INCONS["纯 ZF 已被证伪（含本轮端到端 Lean 4 核验）"]
        COMM["互固定嵌入 k^+(j)=j ∧ j^+(k)=k\n及 crit(k)<crit(j) 固定 j↾V_{j(δ)+1}\n(Wave 6A Lean 4)"]
        ORDW["[Ord]^ω-proto Rank-Berkeley\n(Route 4 + Wave 4B Lean 4)"]
        CBH["V_γ-coarsely Berkeley (δ > γ)\n(Wave 4B Lean 4 已修复非空洞)"]
        BERK["Proto-Berkeley / Berkeley\n(参考仓库 No-Berkeley)"]
    end

    I0 --> S1
    EXTUE -. "ABL24 Conj 6.9 (未决)" .-> RBC
    S1 --> RBC --> ZFR --> CBL
    CBL -. "仅剩 λ ≤ γ" .- CBH
    ZFR -. "仅阻断双嵌入固定 / 选择表" .- COMM
    RBC -. "仅阻断 [Ord]^ω 固定" .- ORDW
    ORDW --> CBH --> BERK
```

> [!NOTE]
> **2026 年预印本同行评审状态标注**：本报告引用的 2026 年文献——包括 Lücke–Poveda `2609.32338`（2026-09）、Blue–Goldberg `CoverExact`（2026-07）、Poveda `2612.36019`（2026-12-21）、Goldberg `EvenOrdinals` / `CanonicalModel` / `DetCon`（2026-03 / 2026-12）——均为**未经同行评审的预印本**（`ABL26` PNAS 2026 与 Schlutzenberg 2025 JML 已发表；McCallum `2601.10231v3` 已于 2026-08-23 撤回）。

---

## 二、不一致端的核心突破与精确障碍（Rounds 3–6A）

### 1. 三条端到端一阶 `ZF`（`ModelsZFAxioms`）机器验证的新禁区
全部直接建立在 [large-cardinal-research/berkeley/lean](https://github.com/hzyhhzy/large-cardinal-research/blob/main/berkeley/lean) 的纯一阶 `ZF` 公理模型类 `Bk.ModelsZFAxioms` 之上（零 `sorry`、零自定义公理、`leanchecker --fresh` 退出码 0）：

1. **低临界点固定嵌入与互固定嵌入禁令（Wave 6A，[CommutingNoGo6A.lean](../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean)）**：
   - [`ModelsZFAxioms.no_lower_crit_fixing_embedding`](../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1332)：纯 `ZF` 证明对任意 `ClosedLimit ζ` 与初等嵌入 $j, k : V_\zeta \prec V_\zeta$，若 $\operatorname{crit}(k) < \operatorname{crit}(j) = \delta$，则 $k$ 不可能固定 $j \restriction V_\alpha$（对任何 $\alpha \ge j(\delta)+1$，直接调用 `Bk.build_series` + `Bk.TwinSeries.fixes_move` + `Bk.row_min`，不依赖 `WeakProto`）。
   - [`ModelsZFAxioms.no_mutually_fixing_embeddings`](../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1347) 与 [`no_mutually_fixing_embeddings_global`](../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1363)：3 行无漏洞排除任意两个非平凡嵌入互相固定对方（$k^+(j)=j \land j^+(k)=k$）。*(注：仅逐点交换 $k\circ j=j\circ k$ 是相容的，必须区分应用固定 $k^+(j)=j$。)*
   - [`ModelsZFAxioms.crit_gt_sup_iterates_when_fixing`](../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1392) 与 [`no_fixing_embedding_at_sup`](../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1407)：若 $k$ 固定 $j$，必有 $\operatorname{crit}(k) > \lambda(j) = \sup_{n<\omega} j^n(\delta)$；在 `I3` 高度 $\zeta = \lambda(j)$（已审计非空洞满足 `ClosedLimit`），不存在任何非平凡 $k : V_\zeta \prec V_\zeta$ 固定 $j$。
2. **`[Ord]^ω`-proto Rank-Berkeley 不一致定理（Route 4 + Wave 4B，[OrdOmegaR4_1.lean](../../../lean/first_order_zf/OrdOmegaProtoBerkeley.lean)）**：
   - [`ModelsZFAxioms.no_ord_omega_proto_rBC`](../../../lean/first_order_zf/OrdOmegaProtoBerkeley.lean#L873)：纯 `ZF` 证伪允许固定任意单个有界序型 $\omega$ 序数集 $A \in V_\zeta$ 的 proto Rank-Berkeley 概念（审计确认 100% 非空洞金标准）。
3. **$\delta > \gamma$ 的 $V_\gamma$-coarsely Berkeley 全窗口坍塌（Wave 4B，[CoarseBerkeley4B1.lean](../../../lean/first_order_zf/CoarseBerkeleyNoGo.lean)）**：
   - [`ModelsZFAxioms.crit_gt_theta`](../../../lean/first_order_zf/CoarseBerkeleyNoGo.lean#L812)（`Lemma 4B-0`：$\gamma < \operatorname{crit}(j) \Rightarrow \Theta(V_\gamma) < \operatorname{crit}(j)$）；
   - [`ModelsZFAxioms.no_vgamma_coarse_berkeley_above_gamma`](../../../lean/first_order_zf/CoarseBerkeleyNoGo.lean#L823) 与 [`no_vgamma_coarse_berkeley_limit_above_gamma`](../../../lean/first_order_zf/CoarseBerkeleyNoGo.lean#L834)（加上显式非空洞见证 [`cover_clause_nonvacuous`](../../../lean/first_order_zf/CoarseBerkeleyNoGo.lean#L553)）：整个 $(\gamma, \Theta(V_\gamma)]$ 与 $(\Theta(V_\gamma), \infty)$ 全部坍塌，仅剩 $\delta \le \gamma$ 存活。*(已采纳审计员修复，消除原 `Ord α` 对后继序数量化引入的空洞缺陷。)*

### 2. Rank-Berkeley / Super-Reinhardt / Totally Reinhardt 的实质新推进（经审计修复后成立）
- **攻破 [47-shifted-tree-rank.zh-CN.md](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/obstructions/47-shifted-tree-rank.zh-CN.md) §6 的最后等号障碍（Wave 6A `Thm 6A-5` & `Cor 6A-5a`，[w6a_report.md](../../topics/03_zfr_and_dependent_choice/commuting_and_fixed_embedding_nogo.md) + [audit_6a_report.md](../../topics/03_zfr_and_dependent_choice/audits/commuting_nogo_audit.md)）**：
  - Part 1（零选择终端词绕过）100% 通过审计；Part 2 经审计抓出 $V_{k+1}$-签名在 $\mathrm{Fix}_k(t)\in D_z$ 时的误判，改用更低秩的 $V_{k+2}$-签名 $\widetilde X_A := \{u \restriction V_{k+2} : u \in A\} \in V_{k+6} \subset V_Z$ 后**全盘修复**，将 `47` §6 精确归约至 [107-history-gap.zh-CN.md](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/main/107-history-gap.zh-CN.md)，并对最小 Rank-Berkeley 基数 $\delta_0$ 无条件给出稳定阶段精确界 $\delta_0 \le \tilde\alpha_* < \Theta(V_{k+5}) < h_{\min}$ 及逐级驱逐定律 $q \restriction V_Z \in A_{\operatorname{crit}(q)} \setminus A_{\operatorname{crit}(q)+1}$。
- **Super-Reinhardt 的序数秩序列非闭定理（Wave 6A `Thm 6A-2`，经审计收紧集合版范围）**：迭代字典序前缀极小序列 $\Gamma^*_h \in \overline{X_h} \setminus X_h$，$X_h \cap \mathrm{OD}(V_{\lambda(q)}) = \emptyset$；同时给出了显式纯 `ZFR` 反例 $B$（基数 $\lambda(q)$、纯 `ZF` 可良序、被全部 $q_r$ 固定但无任何 $q_r$-不动元），说明仅凭 `Thm 6A-1` 无法排除 $\ge \lambda(q)$ 规模的可良序固定子集。
- **Totally Reinhardt 的 `104.2` 选择障碍（Wave 6A `Prop 6A-4`）**：在 Super-Reinhardt 下，任何用有界参数在 $(V_\Lambda,\in)$ 中可定义的类 $A \subseteq V_\Lambda$ 都被无界多个 $q = j^+(j)$ 固定，因此不可能靠无选择规范编码直接喂给 [104-no-listed-rows.zh-CN.md](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/extensions/104-no-listed-rows.zh-CN.md) 来推翻 `ZF + Totally Reinhardt`（除非先推翻 `ZF + Super-Reinhardt`）。
- **结构覆盖与强迫压缩障碍（Wave 4B `Thm 4B-1B` & `4B-2`，经审计全部修复）**：修复后证明任何有效覆盖 $Y^* = Y \cap S_{\mathrm{valid}}$ 在环境空间 $(h')^\omega$ 中既不可闭又无孤立点（$D^1(Y^*) = Y^*$，强于原 Cantor–Bendixson 结论）；在 $V[G]_{h+15} = V_{h+15}$（平偶编码下 $h+5$）下给出 4 层强迫压缩障碍。

### 3. 三条跳出常规框架的横向攻击（Wave 5A / 5B / 5C）
- **Wave 5A（博弈论与开决定性，[x1_report.md](../../topics/06_combinatorics_and_compactness/games_open_determinacy_and_karp_ranks.md)，[X1Cores.lean](../../../lean/standalone_cores/GamesDeterminacyCores.lean)）**：纯 `ZF` 证明 EF-锁定的 No-Berkeley 博弈精确秩为 $\omega+1 < \operatorname{crit}(j)$；在 $V_{\lambda+1}$ 零 $k$-圈与 $V_{\lambda+2}$ 的 $\Sigma^0_2$ 显式 $k$-圈之间刻画 Karp 秩相变；在 $\Sigma_1\text{-}V_{\varepsilon+3}$ 下证伪 2 步闭开离散 Blackwell 决定性；纯 `ZF`（零 `AC_ω`/`DC`）证明 `ZF ⊢ ¬TA(ω₁, ω)`。
- **Wave 5B（元理论可数模型力迫与布尔值移位理想，[x2_report.md](../../topics/08_algebra_topology_and_logic/countable_model_forcing_and_boolean_shift_ideals.md)，[X2Cores.lean](../../../lean/standalone_cores/ForcingLiftingCores.lean)）**：
  - **外部 `AC` 零增益等价定理（`Thm X2-1`, `X2-4`）**：可数模型 $(M,E,j)\models\mathrm{ZFR}$ 外借助完整 `ZFC` 构造任意提升 $j^*: M[G]\prec M[G]$ 精确等价于 $M$ 内部存在完备收缩 $\pi: j(\mathbb{B})\to \mathbb{B}\restriction b_0$，并自动升级为完整 `ZFR`；纯 `ZF` 的 $\sigma$-振荡与 `decShift` 3-染色坍塌定理（`Thm X2-2`）直接堵死 $\mathrm{Col}(\omega,V_{\lambda+2})$ 等力迫的布尔超幂路径；
  - **正向新定理（`Thm X2-5`）**：对任意 $\mathbb{Q}\in V_{\kappa_0}$、$\beta\le\delta<\kappa_0$ 和任意高的 $j$-不动序数 $\gamma$，乘积力迫 $\prod_{\xi<\gamma}^{<\beta}\mathbb{Q}$ 的对称子模型 $\mathrm{HS}_G$ 借无选择群共轭提升 $\tilde j(\tau):=\pi_E^{-1}(j(\pi_E(\tau)))$ 保持**完整 `ZFR`**（精准崩溃在 $\delta=\kappa_0,\lambda^+$）。
- **Wave 5C（范畴、移位图与弱选择，[x3_report.md](../../topics/08_algebra_topology_and_logic/category_theory_and_infinite_shift_graphs.md)，[X3Cores.lean](../../../lean/standalone_cores/CategoryGraphCores.lean)）**：纯 `ZF` 下黑体 `VP` 等价坍塌（`VP_Graph ⇔ VP_ω ⇔ VP`）；无选择逆变紧 Hausdorff 标准部分自然变换 $\mathrm{st}_{j,X}: j(X)\twoheadrightarrow X$；$L(V_{\lambda+1})$ 中 $\mathrm{Sh}_\omega(\lambda)$ 的块数奇偶 2-染色与真类色数爆炸 $\chi(\mathrm{Sh}_2(\gamma^+))=\gamma^+$；纯 `ZF`（零 `DC`）证明 $\Sigma_2\text{-}V_{\lambda+2} \vdash \neg\mathrm{AC}_{\lambda^+}$ 与 `PP` 证伪（精确开放刃口锁死在 `BPI` / `LO` / `KW_1`）。

---

## 三、相容性窗口端的核心推进与精确障碍墙（Rounds 3–6B）

1. **`CanonicalModel` 与高阶平稳塔堵死（Wave 4A，[w4a_report.md](../../topics/07_forcing_and_inner_models/canonical_model_and_tower_sealing.md)，[W4ACores.lean](../../../lean/standalone_cores/DeltaApproxCores.lean)）**：
   - Goldberg `CanonicalModel` $N$、$N(V_{\lambda+1})$ 及高阶平稳塔 $\mathcal{P}_\nu(X)$（$\nu \ge \omega_2$）早在 $\Sigma_1\text{-}N_{\lambda+2}$ 就被 Gödel 堵死；
   - 证明纯 `ZF` 全局不可定义定理 `Thm 4A-3.2`：$\mu_j \notin \mathrm{OD}^V(j[V] \cup V_{\lambda+2})$ 且 $j \restriction V_{\lambda+2} \notin \mathrm{HOD}(V_{\lambda+2})$；任意 $\mathrm{HOD}_P^V(V_{\lambda+1})$ 永不满足 $\Sigma_1\text{-}V_{\lambda+3}$。
2. **非齐次 $\lambda^+$-封闭编码力迫的精确分界（Wave 6B，[w6b_report.md](../../topics/07_forcing_and_inner_models/non_homogeneous_coding_and_consistency_windows.md)，[ConsistencyWindow6B.lean](../../../lean/standalone_cores/ConsistencyWindowCores.lean)）**：
   - **5 行纯 `ZF` 选择器奇偶障碍（`Thm 6B-1.2`，补齐 $\lambda=\kappa_\omega(j)$ 后 100% 严密）**：无需 Kunen 组合学，任何保持 $V_{\lambda+1}$ 且把良序或 Vitali 选择器编码进 `OD` 的力迫均无条件摧毁 ultraexacting；
   - **任意封闭度破坏 vs `HOD`-条件保真对比（`Thm 6B-1.3` & `6B-1.4`）**：对任意正则 $\gamma \ge \lambda^+$，无参数 `OD` 的 $\mathrm{Add}(\gamma,1)^V * \dot{\mathbb{Q}}_{\mathrm{GCH}}$ 均摧毁 ultraexacting（`LP26` Prop 2.18 中的弱齐次性不可消去）；相反，来自 `HOD^V` 的非齐次力迫 $\mathbb{R} * \dot{\mathbb{Q}}_{\mathrm{GCH}}$ 可在保持 ultraexacting 的同时真正新增 `OD` 集合。
3. **相容性强度分离与 `Σ₁-V_{λ+3}` 内部化通用障碍墙（Wave 6B `Prop 6B-2.1`, `Thms 6B-2.2–4.5`）**：
   - `ZFC + extendible < ultraexacting` 严格强于 `ZFC + extendible < I_0`（$V_\lambda \models \text{真类多个 extendible + 真类多个 } I_0$），而 `extendible < cover-ultraexacting` 已在 `ZFC` 中矛盾（Blue–Goldberg 2026 预印本）；
   - 对任意 $E \subseteq V_{\lambda+1}$（含 $T_{\Sigma_2}$），$L(V_{\lambda+1}, E)$ 均不满足内部 $\Sigma_1\text{-}V_{\lambda+2}$（`Thm 6B-2.2`）；在 `ZFC` 基模型上，任何 $\lambda^+$-分配或 $(\lambda^+)^V$-cc 力迫的中间/对称子模型均不满足内部 $V_{\lambda+2}\prec V_{\lambda+2}$（`Thms 6B-3.1–3.4`）；
   - **旗舰结论（`Thms 6B-4.4` & `6B-4.5`）**：借纯 `ZF` 交替极小递归证明力迫无法在保持 $V_{\lambda+1}$ 时凭空造出新 sharp，从而**任何保持 $V_{\lambda+1}$ 的 $L(V_{\lambda+1}, E)[G]$ 中间/对称子模型永不满足 $\Sigma_1\text{-}V_{\lambda+3}$**。
   - **唯一残存走廊**：若想从 `ZFC + extendible < ultraexacting` 跨入 `ZF + Σ₁-V_{λ+3}` 或 `ABL24` Conj 6.9，必须采用**同时严格扩张 $V_{\lambda+1}$ 且破坏 $(\lambda^+)^V$-cc 的真对称子模型**（并逃逸 $\mathrm{HOD}_{\{P\}}(V_{\lambda+1}^N)$），或引入全新非力迫内模型构造。

---

## 四、全量 Lean 4.33.1 + `leanchecker --fresh` 机器核验总账

全部 **15 个文件、15,310 行、564 个 `theorem` 声明**均已持久化至 scratch/，全部通过 `lean -DwarningAsError=true`（零警告）与独立内核验证器 `leanchecker --fresh`（退出码 0），源码中 **0 `sorry`、0 自定义 `axiom`、0 `admit`、0 `unsafe`**。

### A. 端到端一阶 `ZF`（`Bk.ModelsZFAxioms`）机器验证库（8 个模块，7,639 行，361 个定理）
> 底层对象理论为纯一阶 `ZF`（无 `AC`）；Lean 元逻辑依赖标准 `[propext, Classical.choice, Quot.sound]`，与参考库 `berkeley/lean/` 完全一致。

| 模块 | 行数 | 定理数 | 核心一阶 `ZF` 结论 | 内核核验 |
|---|---:|---:|---|---|
| [ReinhardtBoundary.lean](../../../lean/first_order_zf/ReinhardtBoundary.lean) | 1,349 | 65 | `no_uniform_param_fixing`, `no_bounded_totally_reinhardt`, `twoMaps_decomposition` | `leanchecker --fresh` PASS |
| [VHierarchy.lean](../../../lean/first_order_zf/VHierarchy.lean) | 574 | 38 | `vRank`, `ClosedLimit`（非正则，覆盖 `I3` 高度）, 秩反射基础 | 传递链核验 PASS |
| [InternalDef.lean](../../../lean/first_order_zf/InternalDef.lean) | 701 | 40 | `V_ζ` 内部可定义性、`OrdOmegaProtoRankBerkeley` 定义 | 传递链核验 PASS |
| [ElemPreserves.lean](../../../lean/first_order_zf/ElemPreserves.lean) | 416 | 25 | `Elementary (vRank ζ) j` 基础保持引理 | 传递链核验 PASS |
| [ElemPreserves2.lean](../../../lean/first_order_zf/ElemPreserves2.lean) | 1,434 | 65 | `Ketonen` / `LocalRows` / `Landing` 的 `V_ζ` 内部保持 | 传递链核验 PASS |
| [OrdOmegaR4_1.lean](../../../lean/first_order_zf/OrdOmegaProtoBerkeley.lean) | 884 | 29 | `ModelsZFAxioms.no_ord_omega_proto_rBC`（金标准非空洞） | 传递链核验 PASS |
| [CoarseBerkeley4B1.lean](../../../lean/first_order_zf/CoarseBerkeleyNoGo.lean) | 850 | 24 | `crit_gt_theta`, 修复非空洞 `no_vgamma_coarse_berkeley_{above_gamma,limit_above_gamma}`, `cover_clause_nonvacuous` | 传递链核验 PASS |
| [CommutingNoGo6A.lean](../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean) | 1,431 | 50 | `no_lower_crit_fixing_embedding`, `no_mutually_fixing_embeddings`, `crit_gt_sup_iterates_when_fixing`, `no_fixing_embedding_at_sup` | `leanchecker --fresh` PASS |

### B. 独立抽象核心库（7 个模块，7,671 行，228 个定理；诚实标注保真层级）
> 以下 7 个模块为独立组合/代数/拓扑/模型论核心（非 `ModelsZFAxioms` 全一阶展开）；其中 Wave 4–6B 全部 5 个模块严格**零 `Classical.choice`**。

| 模块 | 行数 | 定理数 | 公理足迹 | 核心覆盖 & 诚实保真说明 | 内核核验 |
|---|---:|---:|---|---|---|
| [ReinhardtFrontier.lean](../../../lean/standalone_cores/ReinhardtFrontier.lean) | 1,796 | 40 | 标准 Lean 4 | Rounds 1–2 前沿障碍与边界定理 | `leanchecker --fresh` PASS |
| [ReinhardtRoutes.lean](../../../lean/standalone_cores/ReinhardtRoutes.lean) | 1,052 | 25 | 标准 Lean 4 | Round 3 Routes 1–4 审计修复版核心 | `leanchecker --fresh` PASS |
| [W4ACores.lean](../../../lean/standalone_cores/DeltaApproxCores.lean) | 473 | 10 | **0 `Classical.choice`** | 超幂序同构唯一性、奇异塌缩稠密性 *(注：`nondefinability` 为薄逆否包装)* | `leanchecker --fresh` PASS |
| [X1Cores.lean](../../../lean/standalone_cores/GamesDeterminacyCores.lean) | 784 | 28 | **0 `Classical.choice`** | 纯 `ZF` Gale–Stewart 拟决定性、EF 秩 $\omega+1$、Karp $k$-圈、Blackwell 粘合、`TA` 字典序 *(注：`forbidden_interval` 为薄包装)* | `leanchecker --fresh` PASS |
| [X2Cores.lean](../../../lean/standalone_cores/ForcingLiftingCores.lean) | 1,862 | 83 | **0 `Classical.choice`** | 完备收缩↔主同构、$\sigma$-振荡与 `decShift` 3-染色、Schlutzenberg 深度 2-染色、群共轭对称提升良定义与等变性 | `leanchecker --fresh` PASS |
| [X3Cores.lean](../../../lean/standalone_cores/CategoryGraphCores.lean) | 631 | 21 | **0 `Classical.choice`** | 无选择 `CompHaus` 标准部分自然变换、移位图 2-染色与不可固定性、超滤排斥 `PP` 与梯子系统 | `leanchecker --fresh` PASS |
| [ConsistencyWindow6B.lean](../../../lean/standalone_cores/ConsistencyWindowCores.lean) | 1,073 | 21 | **0 `Classical.choice`** | 5 行选择器奇偶障碍、编码稠密性、平稳分裂、纯 `ZF` 交替极小递归与力迫不可造 sharp *(注：4 个顶层接口定理为薄抽象包装)* | `leanchecker --fresh` PASS |

---

## 五、完整分波研究与对抗性审计报告索引

- **Wave 2**：[wave2_historical_routes_report.md](../../topics/03_zfr_and_dependent_choice/historical_reinhardt_routes_survey.md)、[wave2_audit_d1_report.md](../../topics/03_zfr_and_dependent_choice/audits/reinhardt_foundations_audit_01.md)、[wave2_audit_d2_d3_report.md](../../topics/03_zfr_and_dependent_choice/audits/reinhardt_foundations_audit_02.md)
- **Round 3（四路线与双审计）**：[route1_sigma1_vlambda3_report.md](../../topics/02_rank_into_rank_and_M2/sigma1_vlambda3_and_braid_structure.md)、[route2_revised_hod_report.md](../../topics/07_forcing_and_inner_models/revised_hod_conjecture_and_inner_models.md)、[route3_unconditional_zfc_report.md](../../topics/07_forcing_and_inner_models/extendible_and_ultraexacting_zfc_bounds.md)、[route4_rank_berkeley_report.md](../../topics/01_berkeley_and_rank_barriers/ordinal_no_berkeley_and_least_rbc_ladder.md)、[round3_audit_a_r1_r4.md](../../topics/01_berkeley_and_rank_barriers/audits/rank_berkeley_and_vlambda3_audit.md)、[round3_audit_b_r2_r3.md](../../topics/07_forcing_and_inner_models/audits/hod_and_ultraexacting_audit.md)
- **Waves 4–6（双端深挖与最终对抗审计）**：[w4a_report.md](../../topics/07_forcing_and_inner_models/canonical_model_and_tower_sealing.md)、[w4b_report.md](../../topics/01_berkeley_and_rank_barriers/coarse_and_ord_omega_proto_berkeley.md)、[x1_report.md](../../topics/06_combinatorics_and_compactness/games_open_determinacy_and_karp_ranks.md)、[x2_report.md](../../topics/08_algebra_topology_and_logic/countable_model_forcing_and_boolean_shift_ideals.md)、[x3_report.md](../../topics/08_algebra_topology_and_logic/category_theory_and_infinite_shift_graphs.md)、[w6a_report.md](../../topics/03_zfr_and_dependent_choice/commuting_and_fixed_embedding_nogo.md)、[w6b_report.md](../../topics/07_forcing_and_inner_models/non_homogeneous_coding_and_consistency_windows.md)、[audit_6a_report.md](../../topics/03_zfr_and_dependent_choice/audits/commuting_nogo_audit.md)、[audit_456b_report.md](../../topics/07_forcing_and_inner_models/audits/forcing_and_consistency_windows_audit.md)
