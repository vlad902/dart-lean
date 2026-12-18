module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.ChainConditions.BassTheoremP
public import DartLean.Slop.Regular.BiregularPatching

/-! # Maximal two-sided ideals of semilocal rings

Everything is stated for an arbitrary ring `B`; "left ideal" means Mathlib's `Ideal B`.

* **Maximal two-sided ideals.** A coatom of `TwoSidedIdeal B` contains `J(B)`
  (`jacobson_le_of_isCoatom`); every proper two-sided ideal lies under one
  (`exists_isCoatom_ge`); when `B` is semilocal there are finitely many (`finite_coatoms`), a
  prime two-sided ideal containing `J(B)` is maximal (`isCoatom_of_prime`), and the quotient by a
  maximal one is simple Artinian (`isSimpleRing_quotient`).
* **Left ideals without maximal submodules** in a semilocal ring satisfy `U ≤ J(B) • U`
  (`le_jacobson_smul_of_no_maximal`), because `U ⧸ J(B) • U` is a semisimple module.
-/

@[expose] public section

universe u

namespace DartLean.Semilocal


section Coatoms

variable {B : Type u} [Ring B]

/-- If a two-sided ideal `I` is not below the maximal two-sided ideal `M`, then `1 = m + i` with
`m ∈ M` and `i ∈ I`. -/
theorem exists_add_eq_one_of_isCoatom {M I : TwoSidedIdeal B} (hM : IsCoatom M) (hIM : ¬ I ≤ M) :
    ∃ m ∈ M, ∃ i ∈ I, m + i = 1 := by
  have hlt : M < M ⊔ I := lt_of_le_of_ne le_sup_left fun h => hIM (h ▸ le_sup_right)
  have h1 : (1 : B) ∈ M ⊔ I := (hM.2 _ hlt).symm ▸ TwoSidedIdeal.mem_top B
  exact TwoSidedIdeal.mem_sup.mp h1

/-- A maximal two-sided ideal contains the Jacobson radical. -/
theorem jacobson_le_of_isCoatom {M : TwoSidedIdeal B} (hM : IsCoatom M) :
    Ring.jacobson B ≤ M.asIdeal := by
  intro j hj
  rw [TwoSidedIdeal.mem_asIdeal]
  by_contra hjM
  have hIM : ¬ (Ring.jacobson B).toTwoSided ≤ M := fun h => hjM (h (Ideal.mem_toTwoSided.mpr hj))
  obtain ⟨m, hm, k, hk, hmk⟩ := exists_add_eq_one_of_isCoatom hM hIM
  have hu : IsUnit (1 + k * (-1)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp (Ideal.mem_toTwoSided.mp hk) (-1)
  have hm' : m = 1 + k * (-1) := by rw [mul_neg_one, ← hmk, add_neg_cancel_right]
  obtain ⟨u, hu⟩ := hu
  have h1 : (1 : B) ∈ M := by
    have := M.mul_mem_left ((u⁻¹ : Bˣ) : B) m hm
    rwa [hm', ← hu, Units.inv_mul] at this
  exact hM.1 ((TwoSidedIdeal.one_mem_iff M).mp h1)

/-- Every proper two-sided ideal lies under a maximal two-sided ideal. -/
theorem exists_isCoatom_ge {I : TwoSidedIdeal B} (hI : I ≠ ⊤) : ∃ M, IsCoatom M ∧ I ≤ M :=
  TwoSidedIdeal.exists_le_coatom hI

/-- A maximal two-sided ideal is prime: `I ⊓ K ≤ M` forces `I ≤ M` or `K ≤ M`. -/
theorem le_or_le_of_inf_le_of_isCoatom {M I K : TwoSidedIdeal B} (hM : IsCoatom M)
    (h : I ⊓ K ≤ M) : I ≤ M ∨ K ≤ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨m, hm, i, hi, hmi⟩ := exists_add_eq_one_of_isCoatom hM hc.1
  obtain ⟨m', hm', k, hk, hmk⟩ := exists_add_eq_one_of_isCoatom hM hc.2
  have hik : i * k ∈ M :=
    h (show _ ∈ I ⊓ K from ⟨I.mul_mem_right _ _ hi, K.mul_mem_left _ _ hk⟩)
  have h1 : (1 : B) ∈ M := by
    have : (1 : B) = m * (m' + k) + i * m' + i * k := by
      rw [hmk, mul_one, add_assoc, ← mul_add, hmk, mul_one, hmi]
    rw [this]
    exact M.add_mem (M.add_mem (M.mul_mem_right _ _ hm) (M.mul_mem_left _ _ hm')) hik
  exact hM.1 ((TwoSidedIdeal.one_mem_iff M).mp h1)

/-- A semilocal ring has only finitely many maximal two-sided ideals: distinct maximal ideals
`M₀, M₁, …` would give the strictly descending chain `M₀ ⊋ M₀ ∩ M₁ ⊋ ⋯` of left ideals containing
`J(B)`, contradicting the Artinian property of `B ⧸ J(B)`. -/
theorem finite_coatoms (h : P_24 B) : {M : TwoSidedIdeal B | IsCoatom M}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let N : ℕ → TwoSidedIdeal B := fun n => (e n : TwoSidedIdeal B)
  have hN : ∀ n, IsCoatom (N n) := fun n => (e n).property
  have hinj : Function.Injective N := fun a b hab => e.injective (Subtype.ext hab)
  let D : ℕ → TwoSidedIdeal B := fun n => Nat.rec ⊤ (fun k Dk => Dk ⊓ N k) n
  have hDsucc : ∀ n, D (n + 1) = D n ⊓ N n := fun n => rfl
  have hD : Antitone D := antitone_nat_of_succ_le fun n => by rw [hDsucc]; exact inf_le_left
  have hJD : ∀ n, Ring.jacobson B ≤ (D n).asIdeal := by
    intro n
    induction n with
    | zero => exact fun x _ => TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.mem_top B)
    | succ k ih =>
      intro x hx
      rw [TwoSidedIdeal.mem_asIdeal, hDsucc, _root_.TwoSidedIdeal.mem_inf]
      exact ⟨TwoSidedIdeal.mem_asIdeal.mp (ih hx),
        TwoSidedIdeal.mem_asIdeal.mp (jacobson_le_of_isCoatom (hN k) hx)⟩
  -- `D n ≤ X` for a maximal `X` forces `N i ≤ X` for some `i < n`.
  have hprime : ∀ n, ∀ X : TwoSidedIdeal B, IsCoatom X → D n ≤ X → ∃ i < n, N i ≤ X := by
    intro n
    induction n with
    | zero => exact fun X hX hle => absurd (top_le_iff.mp hle) hX.1
    | succ k ih =>
      intro X hX hle
      rw [hDsucc] at hle
      rcases le_or_le_of_inf_le_of_isCoatom hX hle with h1 | h1
      · obtain ⟨i, hi, hiX⟩ := ih X hX h1
        exact ⟨i, Nat.lt_succ_of_lt hi, hiX⟩
      · exact ⟨k, Nat.lt_succ_self k, h1⟩
  have : IsArtinianRing (B ⧸ Ring.jacobson B) := h
  let π := Ideal.Quotient.mk (Ring.jacobson B)
  let g : ℕ → Ideal (B ⧸ Ring.jacobson B) := fun n => (D n).asIdeal.map π
  have hg : Antitone g := fun a b hab => Ideal.map_mono (TwoSidedIdeal.asIdeal.monotone (hD hab))
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hg
  have key : D n ≤ N n := by
    intro x hx
    have hx' : π x ∈ g (n + 1) := hn (n + 1) n.le_succ ▸ Ideal.mem_map_of_mem π
      (TwoSidedIdeal.mem_asIdeal.mpr hx)
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hx'
    have hxy : x - y ∈ Ring.jacobson B := Ideal.Quotient.eq.mp hyx.symm
    have hxD : x ∈ (D (n + 1)).asIdeal := by
      simpa using Submodule.add_mem _ (hJD (n + 1) hxy) hy
    rw [TwoSidedIdeal.mem_asIdeal, hDsucc, _root_.TwoSidedIdeal.mem_inf] at hxD
    exact hxD.2
  obtain ⟨i, hi, hle⟩ := hprime n (N n) (hN n) key
  rcases (hN i).le_iff.mp hle with htop | heq
  · exact (hN n).1 htop
  · exact hi.ne (hinj heq).symm

/-- In a semilocal ring, a prime two-sided ideal containing `J(B)` is maximal.

Write `N ⊋ M`. In the semisimple ring `B ⧸ J(B)` the image of `N` has a complement, so there is
`e ∈ N` with `n ≡ n e (mod J)` for every `n ∈ N`. Applied to `n = e r` this gives
`e r (1 - e) ∈ J ⊆ M` for all `r`, so `e ∈ M` (then `N ≤ M`) or `1 - e ∈ M` (then `1 ∈ N`). -/
theorem isCoatom_of_prime (h : P_24 B) {M : TwoSidedIdeal B} (hM : M ≠ ⊤)
    (hprime : ∀ a b : B, (∀ r, a * r * b ∈ M) → a ∈ M ∨ b ∈ M)
    (hJ : Ring.jacobson B ≤ M.asIdeal) : IsCoatom M := by
  refine ⟨hM, fun N hMN => ?_⟩
  have : IsArtinianRing (B ⧸ Ring.jacobson B) := h
  have : IsSemisimpleRing (B ⧸ Ring.jacobson B) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson B)
  let π := Ideal.Quotient.mk (Ring.jacobson B)
  obtain ⟨K, hK⟩ := exists_isCompl (N.asIdeal.map π)
  have h1 : (1 : B ⧸ Ring.jacobson B) ∈ N.asIdeal.map π ⊔ K := hK.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e', he', k', hk', hek⟩ := Submodule.mem_sup.mp h1
  obtain ⟨e, heN, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp he'
  have heN' : e ∈ N := TwoSidedIdeal.mem_asIdeal.mp heN
  have hfix : ∀ n ∈ N, n - n * e ∈ Ring.jacobson B := by
    intro n hn
    rw [← Ideal.Quotient.eq]
    have hmem : π n - π (n * e) ∈ N.asIdeal.map π ⊓ K := by
      refine ⟨?_, ?_⟩
      · rw [← map_sub]
        exact Ideal.mem_map_of_mem π (TwoSidedIdeal.mem_asIdeal.mpr (N.sub_mem hn
          (N.mul_mem_left n e heN')))
      · have hk'' : k' = 1 - π e := by rw [← hek, add_sub_cancel_left]
        rw [map_mul, ← mul_one (π n), mul_assoc, one_mul, ← mul_sub, ← hk'']
        exact K.mul_mem_left _ hk'
    rw [hK.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  have hpr : ∀ r, e * r * (1 - e) ∈ M := by
    intro r
    have := hfix (e * r) (N.mul_mem_right _ _ heN')
    rw [mul_sub, mul_one]
    exact TwoSidedIdeal.mem_asIdeal.mp (hJ this)
  rcases hprime e (1 - e) hpr with heM | heM
  · refine absurd (fun n hn => ?_) hMN.not_ge
    have := M.add_mem (TwoSidedIdeal.mem_asIdeal.mp (hJ (hfix n hn))) (M.mul_mem_left n e heM)
    rwa [sub_add_cancel] at this
  · have := N.add_mem (hMN.le heM) heN'
    rw [sub_add_cancel] at this
    exact (TwoSidedIdeal.one_mem_iff N).mp this

/-- In a semilocal ring, the quotient by a maximal two-sided ideal is simple Artinian. -/
theorem isSimpleRing_quotient (h : P_24 B) {M : TwoSidedIdeal B} (hM : IsCoatom M) :
    IsSimpleRing M.ringCon.Quotient ∧ IsArtinianRing M.ringCon.Quotient := by
  let π := M.ringCon.mk'
  have hker (x : B) : π x = 0 ↔ x ∈ M := (RingCon.eq M.ringCon).trans (M.mem_iff x).symm
  refine ⟨TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hM, ?_⟩
  have : IsArtinianRing (B ⧸ Ring.jacobson B) := h
  let φ : B ⧸ Ring.jacobson B →+* M.ringCon.Quotient :=
    Ideal.Quotient.lift (Ring.jacobson B) π fun a ha =>
      (hker a).mpr (TwoSidedIdeal.mem_asIdeal.mp (jacobson_le_of_isCoatom hM ha))
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := M.ringCon.mk'_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact hφ.isArtinianRing

end Coatoms

section NoMaximal

variable {B : Type u} [Ring B]

/-- In a semilocal ring, a left ideal `U` without a maximal submodule satisfies `U ≤ J(B) • U`:
otherwise `U ⧸ J(B) • U` is a nonzero semisimple module and has a maximal submodule, whose
preimage is maximal in `U`. -/
theorem le_jacobson_smul_of_no_maximal (h : P_24 B) {U : Ideal B}
    (hU : ¬ ∃ M : Ideal B, M ≤ U ∧ M ≠ U ∧ ∀ M' : Ideal B, M ≤ M' → M' ≤ U → M' = M ∨ M' = U) :
    U ≤ Ring.jacobson B • U := by
  by_contra hle
  have : IsArtinianRing (B ⧸ Ring.jacobson B) := h
  have hss : IsSemisimpleRing (B ⧸ Ring.jacobson B) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson B)
  set N : Submodule B U := Ring.jacobson B • (⊤ : Submodule B U) with hN
  have hNtop : N ≠ ⊤ := by
    intro hNt
    apply hle
    intro x hx
    have hmem : (⟨x, hx⟩ : U) ∈ N := hNt ▸ Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := U.subtype) hmem
    rwa [hN, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at this
  have : Nontrivial (U ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hNtop
  have := isSemisimpleModule_quotient_jacobson_smul_top hss U
  obtain htop | ⟨P, hP, -⟩ := IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule B (U ⧸ N))
  · exact absurd htop bot_ne_top
  have : IsSimpleModule B ((U ⧸ N) ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
  have hC : IsCoatom (LinearMap.ker (P.mkQ ∘ₗ N.mkQ)) :=
    LinearMap.isCoatom_ker_of_surjective (P.mkQ_surjective.comp N.mkQ_surjective)
  set C := LinearMap.ker (P.mkQ ∘ₗ N.mkQ)
  apply hU
  refine ⟨C.map U.subtype, Submodule.map_subtype_le _ _, fun heq => hC.1 ?_, fun M' h1 h2 => ?_⟩
  · rw [← Submodule.comap_map_eq_of_injective U.injective_subtype C, heq,
      Submodule.comap_subtype_self]
  · have hle' : C ≤ Submodule.comap U.subtype M' := by
      rw [← Submodule.map_le_iff_le_comap]
      exact h1
    have hback : (Submodule.comap U.subtype M').map U.subtype = M' := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr h2]
    rcases hC.le_iff.mp hle' with htop | heq
    · right
      rw [← hback, htop, Submodule.map_top, Submodule.range_subtype]
    · left
      rw [← hback, heq]

end NoMaximal

end DartLean.Semilocal
