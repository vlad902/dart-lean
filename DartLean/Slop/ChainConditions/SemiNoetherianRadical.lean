module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Radicals.LocalRingBasic

@[expose] public section

universe u

/-! # Radical arguments for semi-Noetherian (`P_176`) rings

Elementary consequences of "every nonzero left ideal has a maximal submodule" (Shock's
*Max* condition on `R` as a left module over itself), used by `T_100363`, `T_100364`,
`T_100365`.  The engine is `smul_mem_of_maximal`: if `M` is a maximal submodule of `N` then
`J(R) • N ≤ M` (the Jacobson radical annihilates the simple module `N ⧸ M`), proved elementwise
from the left-quasi-regularity characterization `Ideal.mem_jacobson_iff`.

* `jacobson_eq_bot_of_le_mul`: left semi-Noetherian and `J ≤ J * J` ⟹ `J = 0`.
* `eq_bot_of_le_jacobson_mul`: left semi-Noetherian and `B ≤ J * B` ⟹ `B = 0` (any left ideal `B`).
* `wellFoundedGT_principal_of_isLocalRing`: local and left semi-Noetherian ⟹ ACC on principal
  left ideals.
* `isPrincipal_of_le_of_chain`, `isNoetherianRing_of_chain_decomposition`: inside a left ideal
  whose subideals form a chain, every subideal of a left semi-Noetherian ring is principal; so a
  ring that is a (finite or not) sum of such left ideals is left Noetherian.
-/

namespace DartLean.SemiNoetherianRadical

variable {R : Type u} [Ring R]

/-- **`J(R)` annihilates `N ⧸ M` for a maximal submodule `M < N`** (elementwise): for `a ∈ J(R)`
and `b ∈ N`, `a • b ∈ M`.  If not, `M ⊔ R(a • b) = N ∋ b`, so `b - s a b ∈ M` for some `s`; a left
inverse `w` of `1 - s a` (`Ideal.mem_jacobson_iff`) gives `b = w • (b - s a b) ∈ M`, but `b ∉ M`
(else `a • b ∈ M`). -/
theorem smul_mem_of_maximal {X : Type*} [AddCommGroup X] [Module R X] {M N : Submodule R X}
    (hMN : M ≤ N) (hmax : ∀ M' : Submodule R X, M ≤ M' → M' ≤ N → M' = M ∨ M' = N)
    {a : R} (ha : a ∈ Ring.jacobson R) {b : X} (hb : b ∈ N) : a • b ∈ M := by
  by_contra habM
  have hbM : b ∉ M := fun h => habM (M.smul_mem a h)
  have hle : M ⊔ Submodule.span R {a • b} ≤ N :=
    sup_le hMN ((Submodule.span_singleton_le_iff_mem _ _).mpr (N.smul_mem a hb))
  rcases hmax _ le_sup_left hle with h | h
  · exact habM (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rw [← h] at hb
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hb
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [← Ideal.jacobson_bot] at ha
    obtain ⟨w, hw⟩ := Ideal.mem_jacobson_iff.mp ha (-s)
    rw [Ideal.mem_bot, sub_eq_zero] at hw
    apply hbM
    have hy' : y = b - s • a • b := eq_sub_of_add_eq hyz
    have : (w * -s * a + w) • b = w • y := by
      rw [hy', add_smul, mul_smul, mul_smul, smul_sub, neg_smul, smul_neg]
      abel
    rw [hw, one_smul] at this
    rw [this]
    exact M.smul_mem w hy

/-- **Left semi-Noetherian with `J = J²` forces `J = 0`.**  If `J ≠ 0`, the left ideal `J` has
a maximal submodule `M`, and `J ≤ J * J ≤ M` by `smul_mem_of_maximal`. -/
theorem jacobson_eq_bot_of_le_mul (hP : P_176.left R)
    (h : Ring.jacobson R ≤ Ring.jacobson R * Ring.jacobson R) : Ring.jacobson R = ⊥ := by
  by_contra hJ
  obtain ⟨M, hMN, hne, hmax⟩ := hP _ hJ
  refine hne (le_antisymm hMN (h.trans (Ideal.mul_le.mpr fun a ha b hb => ?_)))
  exact smul_mem_of_maximal hMN hmax ha hb

/-- **Nakayama for left semi-Noetherian rings.**  A left ideal `B` with `B ≤ J(R) * B` is zero:
otherwise `B` has a maximal submodule `M`, and `J(R) * B ≤ M` by `smul_mem_of_maximal`.  No finite
generation is needed.  At `R := Rᵐᵒᵖ` this is the right-ideal version for `P_176.right R`. -/
theorem eq_bot_of_le_jacobson_mul (hP : P_176.left R) {B : Ideal R}
    (h : B ≤ Ring.jacobson R * B) : B = ⊥ := by
  by_contra hB
  obtain ⟨M, hMN, hne, hmax⟩ := hP _ hB
  refine hne (le_antisymm hMN (h.trans (Ideal.mul_le.mpr fun a ha b hb => ?_)))
  exact smul_mem_of_maximal hMN hmax ha hb

/-- **Local and left semi-Noetherian ⟹ ACC on principal left ideals.**  Given a strictly
ascending chain `R a₀ ⊊ R a₁ ⊊ ⋯`, write `aₙ = tₙ aₙ₊₁`; `tₙ` is a nonunit (else
`R aₙ₊₁ ≤ R aₙ`), hence in `J(R)`.  For a maximal submodule `M` of `N = ⋃ R aₙ`,
`smul_mem_of_maximal` puts every `aₙ` in `M`, so `N ≤ M`, a contradiction. -/
theorem wellFoundedGT_principal_of_isLocalRing [IsLocalRing R] (hP : P_176.left R) :
    WellFoundedGT {I : Ideal R // I.IsPrincipal} := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  have hf' : ∀ n, (f n).val < (f (n + 1)).val := fun n => f.map_rel_iff.2 n.lt_succ_self
  choose a hspan' using fun n => (f n).property.principal
  have hspan : ∀ n, (f n).val = Ideal.span {a n} := hspan'
  set N : Ideal R := ⨆ n, (f n).val with hN
  have hfN : ∀ n, (f n).val ≤ N := fun n => le_iSup (fun n => (f n).val) n
  have hN0 : N ≠ ⊥ := fun h0 => (hf' 0).ne_bot (le_bot_iff.mp (h0 ▸ hfN 1))
  obtain ⟨M, hMN, hne, hmax⟩ := hP N hN0
  refine hne (le_antisymm hMN (iSup_le fun n => ?_))
  rw [hspan n, Ideal.span_singleton_le_iff_mem]
  have hmem : a n ∈ Ideal.span {a (n + 1)} := by
    rw [← hspan (n + 1)]
    exact (hf' n).le (by rw [hspan n]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
  have htu : ¬ IsUnit t := by
    rintro ⟨u, rfl⟩
    refine (hf' n).not_ge ?_
    rw [hspan n, hspan (n + 1), Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨(u⁻¹ : Rˣ), by rw [← ht, ← mul_assoc, Units.inv_mul, one_mul]⟩
  rw [← ht, ← smul_eq_mul]
  exact smul_mem_of_maximal hMN hmax (IsLocalRing.mem_jacobson_of_not_isUnit htu)
    (hfN (n + 1) (by rw [hspan (n + 1)]; exact Ideal.mem_span_singleton_self _))

/-- **Subideals of a "uniserial" left ideal of a left semi-Noetherian ring are principal.**  If
the left ideals below `U` form a chain and `0 ≠ N ≤ U`, take a maximal submodule `M < N` and
`x ∈ N ∖ M`; then `M < R x ≤ N` by comparability, so `R x = N`. -/
theorem isPrincipal_of_le_of_chain (hP : P_176.left R) {U : Ideal R}
    (hU : ∀ J K : Ideal R, J ≤ U → K ≤ U → J ≤ K ∨ K ≤ J) {N : Ideal R} (hN : N ≤ U) :
    N.IsPrincipal := by
  by_cases h0 : N = ⊥
  · subst h0; exact bot_isPrincipal
  obtain ⟨M, hMN, hne, hmax⟩ := hP N h0
  obtain ⟨x, hxN, hxM⟩ : ∃ x ∈ N, x ∉ M :=
    Set.not_subset.mp fun h => hne (le_antisymm hMN h)
  have hxle : Ideal.span {x} ≤ N := (Ideal.span_singleton_le_iff_mem _).mpr hxN
  rcases hU _ _ (hMN.trans hN) (hxle.trans hN) with h | h
  · rcases hmax _ h hxle with h' | h'
    · exact absurd (h' ▸ Ideal.mem_span_singleton_self x) hxM
    · exact ⟨x, h'.symm⟩
  · exact absurd (h (Ideal.mem_span_singleton_self x)) hxM

/-- **A left semi-Noetherian ring that is a sum of left ideals whose subideals form chains is
left Noetherian.**  Each summand is a Noetherian module (all its subideals are principal, by
`isPrincipal_of_le_of_chain`), `1` lies in finitely many of them, and a finite sum of Noetherian
submodules is Noetherian.  No independence of the summands is needed. -/
theorem isNoetherianRing_of_chain_decomposition (hP : P_176.left R) {ι : Type*}
    {f : ι → Ideal R} (hsup : (⨆ i, f i) = ⊤)
    (hchain : ∀ (i : ι) (J K : Ideal R), J ≤ f i → K ≤ f i → J ≤ K ∨ K ≤ J) :
    IsNoetherianRing R := by
  have hnoeth : ∀ i, IsNoetherian R (f i) := fun i =>
    isNoetherian_submodule.mpr fun N hN =>
      (isPrincipal_of_le_of_chain hP (hchain i) hN).fg
  have h1 : (1 : R) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  have htop : (⨆ i : s, f i) = ⊤ := by
    rw [← iSup_subtype' (p := fun i => i ∈ s) (f := fun i _ => f i)]
    exact (Ideal.eq_top_iff_one _).mpr hs
  rw [isNoetherianRing_iff, ← isNoetherian_top_iff, ← htop]
  infer_instance

end DartLean.SemiNoetherianRadical
