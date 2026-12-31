# Wave 37 Gen-55 Track 2 (`LW-174` — `v1.50.0-gen55` Jubilee!): The $\omega$-Intersection Limit Non-Range Seed $T_\omega$

## Overview
In `LW-171`, we constructed the strictly descending $\omega$-chain of non-range supercompact seeds $T_{n+1} = k_0^{n+1}[V_{\lambda+1}] \in V_{\lambda+2} \setminus k_0[V_{\lambda+2}]$, on which the shift operator $\Phi_{k_0}(P) := k_0[P]$ moves $U_{\ell, T_{n+1}} \twoheadrightarrow_{\mathrm{RK}} U_{\ell, T_{n+2}}$ with no fixed point along the finite iterates.

Taking their $\omega$-intersection inside $M_2 = L(V_{\lambda+3})[P_0]$,
$$T_\omega := \bigcap_{n < \omega} T_{n+1} = \bigcap_{n < \omega} k_0^{n+1}[V_{\lambda+1}] \in \mathcal{P}(V_{\lambda+1}) \subseteq V_{\lambda+2},$$
yields a **non-range fixed point** of $\Phi_{k_0}$ whose derived slice $U_{\ell, T_\omega}$ is an unconditional, lift-independent Rudin–Keisler fixed point orthogonal to all finite-iterate slices $U_{\ell, T_{n+1}}$.

## Formalized Theorems (`Gen55Track2Cores.lean`, `namespace Wave37Gen55`)
All 8 theorems and helper `t2_iterPreimage` are formalized in zero-import, zero-axiom (`[]`) pure constructive Lean 4 (`v4.36.0`):

1. **`omega_intersection_seed_exact_ordinal_trace_is_crit_union_singleton_lambda`** — For all $\xi \le \lambda$, $\xi \in T_\omega \iff (\xi < \kappa_0 \lor \xi = \lambda)$. Hence $T_\omega \cap (\lambda + 1) = \kappa_0 \cup \{\lambda\}$, giving $\delta_1(T_\omega) = \kappa_0$ and $\delta_2(T_\omega) = \lambda$.
2. **`omega_intersection_seed_is_strictly_nonrange_and_strictly_below_all_finite_iterates`** — Because $\delta_1(T_\omega) = \kappa_0 \notin k_0[\mathrm{Ord}]$, $T_\omega \notin k_0[V_{\lambda+2}]$. Moreover $T_\omega \subseteq T_{n+1}$ and $\kappa_{n+1} \in T_{n+1} \setminus T_\omega$, so $T_\omega \subsetneq T_{n+1}$ for all $n : \mathrm{Nat}$.
3. **`k0_direct_image_fixes_omega_intersection_seed_via_injectivity`** — Pure-`ZF` proof (zero Choice) that $k_0[T_\omega] = T_\omega$: the forward inclusion uses $T_{n+1} \subseteq T_n$; the reverse inclusion pulls $u \in T_0 = k_0[V_{\lambda+1}]$ back to $w$ and uses injectivity of $k_0$ on every $T_{n+1} = k_0[T_n]$.
4. **`unconditional_lift_of_k0_fixes_omega_intersection_seed_for_every_lift`** — Since $T_\omega \subseteq T_0 = k_0[V_{\lambda+1}]$, every lift $\ell \in \mathcal{F}_3(k_0)$ satisfies $(\ell k_0)(v) = k_0(v)$ on $T_\omega$, giving $(\ell k_0)[T_\omega] = T_\omega$ unconditionally with no inter-lift agreement hypothesis.
5. **`limit_seed_slice_is_unconditional_rudin_keisler_fixed_point_of_k0_shift`** — By structural recursion on $m : \mathrm{Nat}$, the $m$-fold RK pushforward of $U_{\ell, T_\omega}$ along $\Phi_{k_0}$ equals $U_{\ell, T_\omega}$ itself for every $\ell \in \mathcal{F}_3(k_0)$:
   $$\forall m : \mathrm{Nat},\; \forall X \in V_{\lambda+3},\quad T_\omega \in \ell(\Phi_{k_0}^{-m}[X]) \leftrightarrow T_\omega \in \ell(X).$$
6. **`limit_slice_concentrates_on_full_I0_gap_cell_D_omega_orthogonal_to_all_D_n`** — The 0-definable limit cell $\mathcal{D}_\omega := \{P : \delta_1(P) < \kappa_0 \land \delta_2(P) = \lambda\}$ belongs to $U_{\ell, T_\omega}$ for every $\ell$, is agreed across lifts ($\ell_1(\mathcal{D}_\omega) = \ell_2(\mathcal{D}_\omega)$), and satisfies $\mathcal{D}_\omega \cap \mathcal{D}_n = \emptyset$ for all $n : \mathrm{Nat}$ (since $\kappa_n < \lambda$).
7. **`limit_slice_concentrates_on_k0_image_fixed_subsets_when_phi_self_agrees`** — Because $(\ell \Phi_{k_0})(T_\omega) = T_\omega$ unconditionally, $\mathrm{Fix}(\Phi_{k_0}) = \{P \subseteq V_{\lambda+1} : k_0[P] = P\} \in U_{\ell, T_\omega}$ for every lift $\ell \in \mathcal{F}_3(k_0)$.
8. **`divergent_limit_slices_simultaneously_shatter_k0_fixed_I0_gap_locus`** — Whenever $\ell_1(k_0) = \ell_2(k_0)$, the invariant core $\mathcal{C}_\omega := \mathcal{D}_\omega \cap \mathrm{Fix}(\Phi_{k_0})$ is agreed and belongs to both $U_{\ell_1, T_\omega}$ and $U_{\ell_2, T_\omega}$; any separating witness $X_\omega \in U_{\ell_1, T_\omega} \setminus U_{\ell_2, T_\omega}$ simultaneously shatters $\mathcal{C}_\omega$ into two non-empty $k_0$-invariant-element families.

## Why $T_\omega$ Completes the Seed Chain
- **Exact Contrast with $T_{n+1}$:** On finite iterates $T_{n+1}$, $\Phi_{k_0}$ strictly advances the slice ($U_{\ell, T_{n+1}} \mapsto U_{\ell, T_{n+2}}$). At the limit $T_\omega$, $\Phi_{k_0}$ fixes both the seed ($k_0[T_\omega] = T_\omega$) and the slice ($(\Phi_{k_0})_*(U_{\ell, T_\omega}) = U_{\ell, T_\omega}$) unconditionally.
- **Consistency of Concentration:** A subset $P \subseteq V_{\lambda+1}$ with $\delta_1(P) < \kappa_0$, $\delta_2(P) = \lambda$, and $k_0[P] = P$ is completely consistent (e.g. $P = \delta_1(P) \cup (T_\omega \setminus \kappa_0)$), since $k_0$ fixes $\delta_1(P)$ pointwise, maps $\emptyset$ on $[\kappa_0, \lambda)$ to $\emptyset$, and fixes $\lambda$.
- **Clean Orthogonality:** $\mathcal{D}_\omega$ sits in $\mathcal{A}(\ell_1, \ell_2)$ and is disjoint from every $\mathcal{D}_n$, cleanly isolating the fixed-point limit slice from the entire finite-iterate shift tower.
