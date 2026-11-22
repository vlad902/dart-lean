module

public import DartLean.Slop.Matrix.MatrixHereditary
public import DartLean.Slop.RingProperties.P_75.Meta

@[expose] public section

universe u

namespace DartLean

/-! # The left-ideal lattice of `Mₙ(R)` as the submodule lattice of `Sⁿ`

This file packages, once and for all, the order isomorphism that turns **any purely
lattice-theoretic `MP_2` question** into a question about the free module of rank `n`:

* `Corner.matrixIdealPiOrderIso` — `Ideal (Mₙ(R)) ≃o Submodule S (Fin n → S)`, where
  `S = E_{i₀i₀} Mₙ(R) E_{i₀i₀}` is the corner ring (`≅ R` by `Corner.matrixCornerEquiv`).

It is the composite of two existing halves:

* `Corner.submoduleOrderIso` (`P_75/Meta.lean`) — for a **full** idempotent `e` of `A`, the
  cross-ring order isomorphism `Submodule A M ≃o Submodule eAe ↥(e • M)`, here at `M = A`;
* `Corner.matrixSubEquiv` (`MatrixHereditary.lean`) — `E_{i₀i₀} · Mₙ(R) ≅ Sⁿ` (a matrix supported
  on row `i₀` is the list of its entries in that row), turned into an order isomorphism of
  submodule lattices by Mathlib's `Submodule.orderIsoMapComap`.

The rest of the file is the first customer: the two order-theoretic predicates behind
`PROP_000176` (semi-Noetherian) and `PROP_000177` (semi-Artinian), lifted off `Ideal R` onto a bare
complete lattice (`HasMaximalBelow`, `HasCoverAbove`), with their `OrderIso` transports and — the
actual mathematical content — the fact that both survive passage from `S` to `Sⁿ`
(`hasMaximalBelow_pi`, `hasCoverAbove_pi`).  Classically these are the statements that
semi-Noetherian and semi-Artinian modules are closed under finite direct sums: Năstăsescu–Popescu,
*Anneaux semi-artiniens*, Bull. Soc. Math. France **96** (1968) 357–368; Năstăsescu–Van Oystaeyen,
*Dimensions of Ring Theory*, Ch. 4 (Loewy series).
-/

namespace Corner

open Matrix

/-- **`Ideal (Mₙ(R)) ≃o Submodule S (Sⁿ)`**, for `S = E_{i₀i₀} Mₙ(R) E_{i₀i₀}` the corner at a
diagonal matrix unit (a *full* idempotent, `Corner.matrixUnit_full`, with `S ≅ R` by
`Corner.matrixCornerEquiv`).

The composite of `Corner.submoduleOrderIso` (at the module `M = Mₙ(R)` over itself) with
`Corner.matrixSubEquiv` (`E_{i₀i₀} · Mₙ(R) ≅ Sⁿ`).  Any property of a ring that is a condition on
the lattice `Ideal R` alone therefore satisfies `MP_2` as soon as it survives `S ↦ Sⁿ`. -/
def matrixIdealPiOrderIso {R : Type u} [Ring R] {n : ℕ} (i₀ : Fin n) :
    Ideal (Matrix (Fin n) (Fin n) R) ≃o
      Submodule (matrixUnit_idem (R := R) i₀).Corner
        (Fin n → (matrixUnit_idem (R := R) i₀).Corner) :=
  (submoduleOrderIso (matrixUnit_idem (R := R) i₀) (matrixUnit_full i₀)).trans
    (Submodule.orderIsoMapComap (matrixSubEquiv i₀))

end Corner

/-! ## Two order-theoretic predicates -/

/-- **Every nonzero element of the lattice has a maximal proper "subobject"**: the lattice form of
`PROP_000176` (semi-Noetherian), `P_176.left R = HasMaximalBelow (Ideal R)` by definition. -/
def HasMaximalBelow (L : Type*) [CompleteLattice L] : Prop :=
  ∀ N : L, N ≠ ⊥ → ∃ M : L, M ≤ N ∧ M ≠ N ∧ ∀ M' : L, M ≤ M' → M' ≤ N → M' = M ∨ M' = N

/-- **Every proper element of the lattice has a cover**: the lattice form of `PROP_000177`
(semi-Artinian), `P_177.left R = HasCoverAbove (Ideal R)` by definition. -/
def HasCoverAbove (L : Type*) [CompleteLattice L] : Prop :=
  ∀ N : L, N ≠ ⊤ → ∃ M : L, N ≤ M ∧ M ≠ N ∧ ∀ M' : L, N ≤ M' → M' ≤ M → M' = N ∨ M' = M

/-- `HasMaximalBelow` is an order-theoretic condition, so it transports along any order
isomorphism (`OrderIso.map_bot` is the only extra ingredient). -/
theorem HasMaximalBelow.of_orderIso {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    (f : L ≃o L') (h : HasMaximalBelow L) : HasMaximalBelow L' := by
  intro N hN
  have hb : f.symm N ≠ ⊥ := by
    intro hc
    apply hN
    have := congrArg f hc
    rwa [f.apply_symm_apply, f.map_bot] at this
  obtain ⟨M, hMN, hMne, hmax⟩ := h (f.symm N) hb
  refine ⟨f M, f.le_symm_apply.mp hMN, ?_, ?_⟩
  · intro hc
    exact hMne (by rw [← hc, f.symm_apply_apply])
  · intro M' h1 h2
    rcases hmax (f.symm M') (f.le_symm_apply.mpr h1) (f.symm.map_rel_iff.mpr h2) with hc | hc
    · left
      have := congrArg f hc
      rwa [f.apply_symm_apply] at this
    · right
      exact f.symm.injective hc

/-- `HasCoverAbove` is an order-theoretic condition, so it transports along any order
isomorphism (`OrderIso.map_top` is the only extra ingredient). -/
theorem HasCoverAbove.of_orderIso {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    (f : L ≃o L') (h : HasCoverAbove L) : HasCoverAbove L' := by
  intro N hN
  have ht : f.symm N ≠ ⊤ := by
    intro hc
    apply hN
    have := congrArg f hc
    rwa [f.apply_symm_apply, f.map_top] at this
  obtain ⟨M, hNM, hMne, hmin⟩ := h (f.symm N) ht
  refine ⟨f M, f.symm_apply_le.mp hNM, ?_, ?_⟩
  · intro hc
    exact hMne (by rw [← hc, f.symm_apply_apply])
  · intro M' h1 h2
    rcases hmin (f.symm M') (f.symm.map_rel_iff.mpr h1) (f.symm_apply_le.mpr h2) with hc | hc
    · left
      exact f.symm.injective hc
    · right
      have := congrArg f hc
      rwa [f.apply_symm_apply] at this

/-! ## Both predicates survive `S ↝ Sⁿ` -/

/-- **A finite direct sum of semi-Noetherian modules is semi-Noetherian**, in the only case needed
here: if every nonzero left ideal of `S` has a maximal submodule then so does every nonzero
submodule of the free module `Sⁿ`.

The proof needs no induction on `n` — one coordinate does all the work.  Given `0 ≠ U ≤ Sⁿ` pick
`u ∈ U` and a coordinate `k` with `u k ≠ 0`, so `V := π_k(U)` is a nonzero left ideal; take a
maximal `W < V` and put `K := U ⊓ π_k⁻¹(W)`.  Then `π_k(K) = W` (because `W ≤ V = π_k(U)`), so
`K ≠ U`, and for `K ≤ K' ≤ U` maximality of `W` splits into `π_k(K') = W` — whence `K' ≤ K` — and
`π_k(K') = V`, whence every `u' ∈ U` differs from some `z ∈ K'` by an element of `ker π_k ∩ U ≤ K`,
so `K' = U`.  Năstăsescu–Van Oystaeyen, *Dimensions of Ring Theory*, Ch. 4. -/
theorem hasMaximalBelow_pi {S : Type u} [Ring S] (n : ℕ) (h : HasMaximalBelow (Ideal S)) :
    HasMaximalBelow (Submodule S (Fin n → S)) := by
  classical
  intro U hU
  obtain ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
    by_contra hc
    refine hU ((Submodule.eq_bot_iff U).2 fun x hx => ?_)
    by_contra hx0
    exact hc ⟨x, hx, hx0⟩
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra hc
    refine hu0 (funext fun k => ?_)
    by_contra hk
    exact hc ⟨k, hk⟩
  set π : (Fin n → S) →ₗ[S] S := LinearMap.proj k with hπ
  have hukV : u k ∈ U.map π := Submodule.mem_map.2 ⟨u, huU, rfl⟩
  have hVne : (U.map π : Ideal S) ≠ ⊥ := by
    intro hc
    rw [hc, Submodule.mem_bot] at hukV
    exact hk hukV
  obtain ⟨W, hWV, hWne, hWmax⟩ := h (U.map π) hVne
  have hmapK : (U ⊓ (Submodule.comap π W)).map π = W := by
    refine le_antisymm ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
      exact (Submodule.mem_inf.1 hx).2
    · intro w hw
      obtain ⟨x, hxU, hxw⟩ := Submodule.mem_map.1 (hWV hw)
      refine Submodule.mem_map.2 ⟨x, Submodule.mem_inf.2 ⟨hxU, ?_⟩, hxw⟩
      rw [Submodule.mem_comap, hxw]
      exact hw
  refine ⟨U ⊓ (Submodule.comap π W), inf_le_left, ?_, ?_⟩
  · intro hc
    exact hWne (by rw [← hmapK, hc])
  · intro K' hKK' hK'U
    have hWle : W ≤ K'.map π := by
      rw [← hmapK]; exact Submodule.map_mono hKK'
    rcases hWmax (K'.map π) hWle (Submodule.map_mono hK'U) with hcase | hcase
    · left
      refine le_antisymm (le_inf hK'U fun x hx => ?_) hKK'
      rw [Submodule.mem_comap, ← hcase]
      exact Submodule.mem_map_of_mem hx
    · right
      refine le_antisymm hK'U fun y hy => ?_
      have hyV : π y ∈ K'.map π := by
        rw [hcase]; exact Submodule.mem_map_of_mem hy
      obtain ⟨z, hzK', hz⟩ := Submodule.mem_map.1 hyV
      have hyz : y - z ∈ U ⊓ (Submodule.comap π W) := by
        refine Submodule.mem_inf.2 ⟨U.sub_mem hy (hK'U hzK'), ?_⟩
        rw [Submodule.mem_comap, map_sub, hz, sub_self]
        exact W.zero_mem
      have hsum := K'.add_mem (hKK' hyz) hzK'
      simpa using hsum

/-- **A finite direct sum of semi-Artinian modules is semi-Artinian**, in the only case needed
here: if every proper left ideal of `S` has a cover then so does every proper submodule of the free
module `Sⁿ`.

Again one coordinate suffices, dually to `hasMaximalBelow_pi`.  For `N ≠ ⊤` let
`J k := ι_k⁻¹(N) = {s | s·e_k ∈ N}`; if every `J k` were `⊤` then every `e_k` — hence every element
of `Sⁿ`, by `Finset.univ_sum_single` — would lie in `N`.  Fix `k` with `J k ≠ ⊤`, take a cover
`L ⊋ J k`, and put `M := N ⊔ ι_k(L)`.  For `N ≤ M' ≤ M` the contraction `L' := ι_k⁻¹(M')` is
squeezed between `J k` and `L` (writing an element of `M` as `m + ι_k l`), and the two outcomes of
minimality give `M' = N` and `M' = M` respectively.  Năstăsescu, *Anneaux semi-artiniens*, Bull.
Soc. Math. France **96** (1968) 357–368. -/
theorem hasCoverAbove_pi {S : Type u} [Ring S] (n : ℕ) (h : HasCoverAbove (Ideal S)) :
    HasCoverAbove (Submodule S (Fin n → S)) := by
  classical
  intro N hN
  obtain ⟨k, hk⟩ : ∃ k : Fin n, N.comap (LinearMap.single S (fun _ : Fin n => S) k) ≠ ⊤ := by
    by_contra hc
    have hall : ∀ k : Fin n, N.comap (LinearMap.single S (fun _ : Fin n => S) k) = ⊤ :=
      fun k => not_not.mp fun h' => hc ⟨k, h'⟩
    refine hN (eq_top_iff.2 fun x _ => ?_)
    have hx : ∀ k : Fin n, Pi.single k (x k) ∈ N := by
      intro k
      have hmem : x k ∈ N.comap (LinearMap.single S (fun _ : Fin n => S) k) := by
        rw [hall k]; trivial
      simpa using hmem
    have hsum := Submodule.sum_mem (p := N) (fun k (_ : k ∈ Finset.univ) => hx k)
    rwa [Finset.univ_sum_single] at hsum
  set σ : S →ₗ[S] (Fin n → S) := LinearMap.single S (fun _ : Fin n => S) k with hσ
  obtain ⟨L, hJL, hLne, hLmin⟩ := h (N.comap σ) hk
  obtain ⟨l, hlL, hlJ⟩ : ∃ l ∈ L, l ∉ N.comap σ := by
    by_contra hc
    refine hLne (le_antisymm (fun x hx => ?_) hJL)
    by_contra hx'
    exact hc ⟨x, hx, hx'⟩
  have hsingle_mem : σ l ∈ N ⊔ (Submodule.map σ L) :=
    Submodule.mem_sup_right (Submodule.mem_map_of_mem hlL)
  refine ⟨N ⊔ (Submodule.map σ L), le_sup_left, ?_, ?_⟩
  · intro hcon
    rw [hcon] at hsingle_mem
    exact hlJ hsingle_mem
  · intro M' hNM' hM'M
    have hJL' : N.comap σ ≤ M'.comap σ := Submodule.comap_mono hNM'
    have hL'L : M'.comap σ ≤ L := by
      intro s hs
      obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 (hM'M hs)
      obtain ⟨l', hl'L, hl'⟩ := Submodule.mem_map.1 hy
      have hsl : s - l' ∈ N.comap σ := by
        rw [Submodule.mem_comap, map_sub, hl', ← hmy, add_sub_cancel_right]
        exact hm
      have := L.add_mem (hJL hsl) hl'L
      simpa using this
    rcases hLmin (M'.comap σ) hJL' hL'L with hcase | hcase
    · left
      refine le_antisymm (fun x hx => ?_) hNM'
      obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 (hM'M hx)
      obtain ⟨l', hl'L, hl'⟩ := Submodule.mem_map.1 hy
      have hyM' : y ∈ M' := by
        rw [eq_sub_of_add_eq' hmy]
        exact M'.sub_mem hx (hNM' hm)
      have hl'J : l' ∈ N.comap σ := by
        rw [← hcase, Submodule.mem_comap, hl']
        exact hyM'
      have hyN : y ∈ N := by
        rw [← hl']
        exact hl'J
      rw [← hmy]
      exact N.add_mem hm hyN
    · right
      refine le_antisymm hM'M (sup_le hNM' ?_)
      intro y hy
      obtain ⟨l', hl'L, rfl⟩ := Submodule.mem_map.1 hy
      have hmem : l' ∈ M'.comap σ := by
        rw [hcase]; exact hl'L
      exact hmem

end DartLean
