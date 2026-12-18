module

public import DartLean.Slop.RingTheorems.T_102273.Corner
public import DartLean.Slop.RingTheorems.T_102273.DCC
public import DartLean.Slop.ChainConditions.BassPrincipalLeft
public import DartLean.Slop.Radicals.SemilocalMaxIdeals
public import DartLean.Slop.Modules.ProjectiveQuotientTransfer
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.RingTheorems.T_100004
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.RingProperties.P_176.Def

/-! # Descent to the endomorphism ring of a non-generator

Part of the formalization of `T_102273`, in the A-form of `Duals.lean`: `A` is a right hereditary
left Ore domain, `P` a nonzero finitely generated left ideal whose trace ideal `T = trace P` is
proper, and `C = endo P` its endomorphism ring (`Corner.lean`).

* `pow_jacobson_le_trace`: `J(A)^m ≤ T` for some `m`. The ring `B = A ⧸ T` is right
  hereditary (`T` is idempotent, `ProjQuot.forall_projective_of_surjective`), semilocal and has a
  right T-nilpotent radical (Bass's Theorem P via `wellFoundedLT_principal_quotient`), hence is
  orthogonally finite and right Rickart. By Small's theorem (`T_100004_2`; L. W. Small,
  *Semihereditary rings*, Bull. AMS 73 (1967), 656–658, Corollary 1) `J(B)` is nilpotent.
* `ncard_coatoms_endo_lt`: when `A` is semilocal, `C` has fewer maximal two-sided ideals
  than `A`. A maximal ideal `N` of `C` pulls back to `M(N) = {a | (dual P) a P ⊆ N}`, a prime
  ideal containing `J(A)` (by `mem_jacobson_endo`), hence maximal; `N ↦ M(N)` is injective (a dual
  basis recovers `N` from `M(N)`), and no `M(N)` contains `T` while some maximal ideal does.
* `not_P_176_endo`: if `A` is semilocal but not left semi-Noetherian, neither is `C`.
  A left ideal `U ≠ 0` without maximal submodules satisfies `U = J U`, so it lies in
  `K = ⋂ₙ J^n`; a dual basis of the projective right ideal `J` gives `K = J K`, and with
  `J^m ≤ T` also `K ⊆ J T K`. Then `U' = C (dual P) K P` is a nonzero left ideal of `C` with
  `U' ⊆ J(C) U'`, so it has no maximal submodule.

The overall argument (descending to endomorphism rings of non-generators) is this project's own;
the ingredients are Bass's Theorem P (H. Bass, *Finitistic dimension and a homological
generalization of semi-primary rings*, Trans. AMS 95 (1960), 466–488) and Small's theorem above.
-/

@[expose] public section

universe u

namespace DartLean.HeredOre

open OreLocalization MulOpposite Descent Semilocal

namespace Descent

section Generic

variable {B : Type u} [Ring B]

/-- A maximal two-sided ideal is prime in the elementwise sense. -/
theorem mem_or_mem_of_isCoatom {N : TwoSidedIdeal B} (hN : IsCoatom N) {x y : B}
    (h : ∀ c, x * c * y ∈ N) : x ∈ N ∨ y ∈ N := by
  by_cases hx : x ∈ N
  · exact Or.inl hx
  right
  let S : TwoSidedIdeal B := TwoSidedIdeal.mk' {i | ∀ c, i * c * y ∈ N}
    (fun c => by simp [N.zero_mem])
    (fun {a b} ha hb c => by rw [add_mul, add_mul]; exact N.add_mem (ha c) (hb c))
    (fun {a} ha c => by rw [neg_mul, neg_mul]; exact N.neg_mem (ha c))
    (fun {a b} hb c => by rw [mul_assoc, mul_assoc]; exact N.mul_mem_left _ _ (by
      rw [← mul_assoc]; exact hb c))
    (fun {a b} ha c => by rw [mul_assoc a]; exact ha (b * c))
  have hxS : x ∈ S := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mpr h
  obtain ⟨m, hm, i, hi, hmi⟩ := exists_add_eq_one_of_isCoatom hN fun hle => hx (hle hxS)
  have hi' : ∀ c, i * c * y ∈ N := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ i).mp hi
  have : y = m * y + i * 1 * y := by rw [mul_one, ← add_mul, hmi, one_mul]
  rw [this]
  exact N.add_mem (N.mul_mem_right _ _ hm) (hi' 1)

/-- A left ideal `U` with `U ≤ J U` has no maximal submodule (`J` kills simple modules). -/
theorem not_exists_maximal_of_le_jacobson_smul {U : Ideal B} (h : U ≤ Ring.jacobson B • U) :
    ¬ ∃ M : Ideal B, M ≤ U ∧ M ≠ U ∧ ∀ M' : Ideal B, M ≤ M' → M' ≤ U → M' = M ∨ M' = U := by
  rintro ⟨M, hMU, hne, hmax⟩
  refine hne (le_antisymm hMU (h.trans (Submodule.smul_le.mpr fun j hj u hu => ?_)))
  by_contra hju
  rw [smul_eq_mul] at hju
  have hjuU : j * u ∈ U := U.mul_mem_left j hu
  rcases hmax (M ⊔ Ideal.span {j * u}) le_sup_left
      (sup_le hMU ((Ideal.span_singleton_le_iff_mem _).mpr hjuU)) with h1 | h1
  · exact hju (h1 ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  · have huM : u ∈ M ⊔ Ideal.span {j * u} := h1 ▸ hu
    obtain ⟨m, hm, z, hz, hmz⟩ := Submodule.mem_sup.mp huM
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨w, hw⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj (-r)
    have hum : (1 + -r * j) * u = m := by
      rw [eq_sub_of_add_eq hmz]; noncomm_ring
    have : u ∈ M := by
      have := M.mul_mem_left ((w⁻¹ : Bˣ) : B) (hum ▸ hm)
      rwa [← hw, ← mul_assoc, Units.inv_mul, one_mul] at this
    exact hju (M.mul_mem_left j this)

/-- DCC on principal left ideals passes along surjective ring maps. -/
theorem wf_principal_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hwf : WellFoundedLT {I : Ideal R // I.IsPrincipal}) :
    WellFoundedLT {I : Ideal S // I.IsPrincipal} := by
  suffices h : WellFounded ((· < ·) : {I : Ideal S // I.IsPrincipal} → _ → Prop) from h
  refine RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun g => ?_⟩
  have hlt : ∀ n, g (n + 1) < g n := fun n => g.map_rel_iff.mpr n.lt_succ_self
  choose b hb using fun n => (g n).property.principal
  have hc : ∀ n, ∃ c, c * b n = b (n + 1) := fun n => by
    have : b (n + 1) ∈ (g n : Ideal S) := (hlt n).le (by
      rw [hb (n + 1)]; exact Submodule.mem_span_singleton_self _)
    rw [hb n] at this
    exact Ideal.mem_span_singleton'.mp this
  choose c hc using hc
  choose lift hlift using hf
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → R, x 0 = lift (b 0) ∧ ∀ n, x (n + 1) = lift (c n) * x n :=
    ⟨fun n => Nat.rec (lift (b 0)) (fun n xn => lift (c n) * xn) n, rfl, fun _ => rfl⟩
  have hx : ∀ n, f (x n) = b n := by
    intro n
    induction n with
    | zero => rw [hx0, hlift]
    | succ n ih => rw [hxs, map_mul, ih, hlift, hc]
  let I : ℕ → {I : Ideal R // I.IsPrincipal} := fun n => ⟨Ideal.span {x n}, ⟨x n, rfl⟩⟩
  have hI : Antitone I := antitone_nat_of_succ_le fun n => by
    change Ideal.span {x (n + 1)} ≤ Ideal.span {x n}
    rw [Ideal.span_singleton_le_iff_mem, hxs]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition hI
  have hmem : x N ∈ Ideal.span {x (N + 1)} := by
    have : I (N + 1) = I N := (hN (N + 1) N.le_succ).symm
    rw [show Ideal.span {x (N + 1)} = (I (N + 1) : Ideal R) from rfl, this]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  refine (hlt N).not_ge fun y hy => ?_
  rw [hb N] at hy
  rw [hb (N + 1)]
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [← hx N, ← hr, map_mul, hx, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end Generic

variable {A : Type u} [Ring A] [OreLocalization.OreSet (nonZeroDivisors A)]

/-- The pullback `{a | q a p ∈ W for all q ∈ dual P, p ∈ P}` of a left ideal `W` of `endo P`, a
two-sided ideal of `A`. -/
def pull (P : Ideal A) (W : Ideal (endo P)) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a | ∀ q (hq : q ∈ dual P) p (hp : p ∈ P), qap hq a hp ∈ W}
    (fun q hq p hp => by
      convert W.zero_mem
      exact Subtype.ext (by simp))
    (fun {a b} ha hb q hq p hp => by
      convert W.add_mem (ha q hq p hp) (hb q hq p hp)
      exact Subtype.ext (by simp only [qap_val, map_add, mul_add, add_mul, Subring.coe_add]))
    (fun {a} ha q hq p hp => by
      convert W.neg_mem (ha q hq p hp)
      exact Subtype.ext (by simp only [qap_val, map_neg, mul_neg, neg_mul, Subring.coe_neg]))
    (fun {a b} hb q hq p hp => by
      convert hb (q * ι a) (mul_mem_dual hq a) p hp using 1
      exact Subtype.ext (by simp [mul_assoc]))
    (fun {a b} ha q hq p hp => by
      convert ha q hq (b * p) (P.mul_mem_left b hp) using 1
      exact Subtype.ext (by simp [mul_assoc]))

theorem mem_pull {P : Ideal A} {W : Ideal (endo P)} {a : A} :
    a ∈ pull P W ↔ ∀ q (hq : q ∈ dual P) p (hp : p ∈ P), qap hq a hp ∈ W :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

end Descent

variable {A : Type u} [Ring A] [IsDomain A] [OreLocalization.OreSet (nonZeroDivisors A)]

/-! ### The trace quotient -/

/-- For a nonzero finitely generated left ideal `P`, some power of `J(A)` lies in its
trace ideal. (This is only of interest when `P` is not a generator, i.e. `trace P ≠ ⊤`.) -/
theorem pow_jacobson_le_trace (h70 : P_70.right A) {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) :
    ∃ m, Ring.jacobson A ^ m ≤ trace P := by
  have h71 : P_71.left A := P_71_left_of h70 ⟨inferInstance, ⟨inferInstance⟩⟩
  set T := trace P with hTdef
  have hT0 : T ≠ ⊥ := fun h => hP (le_bot_iff.mp (h ▸ le_trace P))
  let π := Ideal.Quotient.mk T
  -- `A ⧸ T` is right hereditary
  have h70B : P_70.right (A ⧸ T) := by
    let π' : Aᵐᵒᵖ →+* (A ⧸ T)ᵐᵒᵖ := RingHom.op π
    refine ProjQuot.forall_projective_of_surjective π' (fun y => ?_) (fun k hk => ?_) h70
    · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
      exact ⟨op x, by rw [← op_unop y, ← hx]; rfl⟩
    · have hk' : k.unop ∈ T := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg unop hk)
      have hmul := trace_le_mul_self h71 hfg hk'
      rw [← op_unop k]
      refine Submodule.mul_induction_on hmul (fun a ha b hb => ?_) (fun x y hx hy => ?_)
      · refine Submodule.subset_span ⟨op b, op a, ?_, ?_, by rw [op_mul]⟩
        · exact congrArg op (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
        · exact congrArg op (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      · rw [op_add]; exact add_mem hx hy
  have h97 : P_97.right (A ⧸ T) := P_97_right_of_wf (wellFoundedLT_principal_quotient h70 T hT0)
  have h72 : P_72.right (A ⧸ T) := T_59 (T_58 h70B)
  -- `A ⧸ T` is semilocal
  have h24 : P_24 (A ⧸ T) := by
    let g : A →+* (A ⧸ T) ⧸ Ring.jacobson (A ⧸ T) := (Ideal.Quotient.mk _).comp π
    have hg : Function.Surjective g :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker : RingHom.ker g ≠ ⊥ := fun h => hT0 (le_bot_iff.mp fun a ha => by
      rw [← h, RingHom.mem_ker]
      change Ideal.Quotient.mk _ (π a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])
    exact P_24_of_wf_quotient (wf_principal_of_surjective
      (Ideal.Quotient.lift (RingHom.ker g) g fun a ha => (RingHom.mem_ker).mp ha)
      (fun y => by
        obtain ⟨x, rfl⟩ := hg y
        exact ⟨Ideal.Quotient.mk _ x, rfl⟩)
      (wellFoundedLT_principal_quotient h70 (RingHom.ker g) hker))
  have h39 : P_39 (A ⧸ T) := orthogonallyFinite_of_isArtinianRing_quotient h24
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson (A ⧸ T)) :=
    T_100004_2 ⟨h39, Or.inr h72, Or.inr h97⟩
  refine ⟨m, fun x hx => ?_⟩
  have key : ∀ n, ∀ x ∈ Ring.jacobson A ^ n, π x ∈ Ring.jacobson (A ⧸ T) ^ n := by
    intro n
    induction n with
    | zero => intro x _; simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      intro x hx
      rw [Submodule.pow_succ] at hx ⊢
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [map_mul]
        exact Ideal.mul_mem_mul (ih a ha) (Ring.le_comap_jacobson π hb)
      · rw [map_add]; exact add_mem ha hb
  have := key m x hx
  rw [hm, Submodule.zero_eq_bot, Submodule.mem_bot] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

/-! ### Fewer maximal two-sided ideals -/

section Coatoms

variable {P : Ideal A}

/-- Elements `q j p` (`j ∈ J(A)`) lie in every maximal ideal of `endo P`. -/
private theorem jacobson_le_pull (hfg : P.FG) (hP : P ≠ ⊥) {N : TwoSidedIdeal (endo P)}
    (hN : IsCoatom N) : Ring.jacobson A ≤ (pull P N.asIdeal).asIdeal := fun _ hj =>
  TwoSidedIdeal.mem_asIdeal.mpr (mem_pull.mpr fun _ hq _ hp =>
    jacobson_le_of_isCoatom hN (qap_mem_jacobson hfg hP hq hj hp))

private theorem pull_isCoatom (h70 : P_70.right A) (h24 : P_24 A) (hfg : P.FG) (hP : P ≠ ⊥)
    {N : TwoSidedIdeal (endo P)} (hN : IsCoatom N) :
    IsCoatom (pull P N.asIdeal) ∧ ¬ (trace P).toTwoSided ≤ pull P N.asIdeal := by
  have h71 : P_71.left A := P_71_left_of h70 ⟨inferInstance, ⟨inferInstance⟩⟩
  obtain ⟨n, p, q, hp, hq, hpq⟩ := exists_dualBasis h71 hfg hP
  obtain ⟨E, hE, -⟩ := exists_idemMatrix hp hq hpq
  have hTM : ¬ (trace P).toTwoSided ≤ pull P N.asIdeal := by
    intro hle
    have hmem : ∀ k l, qap (hq k) (E k l) (hp l) ∈ N := fun k l =>
      TwoSidedIdeal.mem_asIdeal.mp (mem_pull.mp (hle (Ideal.mem_toTwoSided.mpr
        (Ideal.subset_span ⟨p k, hp k, q l, hq l, hE k l⟩))) _ (hq k) _ (hp l))
    have h1 : (1 : endo P) = ∑ k, ∑ l, qap (hq k) (E k l) (hp l) := by
      apply Subtype.ext
      simp only [Subring.coe_one, AddSubmonoidClass.coe_finsetSum, qap_val, hE]
      exact (sum_sum_sandwich hpq 1).symm.trans (by simp only [mul_one, mul_assoc])
    refine hN.1 ((TwoSidedIdeal.one_mem_iff N).mp ?_)
    rw [h1]
    exact sum_mem fun k _ => sum_mem fun l _ => hmem k l
  refine ⟨isCoatom_of_prime h24 (fun htop => hTM (htop ▸ le_top)) (fun a b hab => ?_)
    (jacobson_le_pull hfg hP hN), hTM⟩
  by_contra hc
  rw [not_or] at hc
  obtain ⟨q₁, hq₁, p₁, hp₁, h1⟩ : ∃ q, ∃ hq : q ∈ dual P, ∃ p, ∃ hp : p ∈ P,
      qap hq a hp ∉ N.asIdeal := by
    by_contra h; push Not at h; exact hc.1 (mem_pull.mpr h)
  obtain ⟨q₂, hq₂, p₂, hp₂, h2⟩ : ∃ q, ∃ hq : q ∈ dual P, ∃ p, ∃ hp : p ∈ P,
      qap hq b hp ∉ N.asIdeal := by
    by_contra h; push Not at h; exact hc.2 (mem_pull.mpr h)
  rw [TwoSidedIdeal.mem_asIdeal] at h1 h2
  rcases mem_or_mem_of_isCoatom hN (x := qap hq₁ a hp₁) (y := qap hq₂ b hp₂) (fun c => by
    obtain ⟨r, hr⟩ := mul_mul_dual_mem c.property hp₁ hq₂
    have := TwoSidedIdeal.mem_asIdeal.mp (mem_pull.mp (hab r) q₁ hq₁ p₂ hp₂)
    convert this using 1
    apply Subtype.ext
    simp only [Subring.coe_mul, qap_val, map_mul, hr]
    simp only [mul_assoc]) with h | h
  · exact h1 h
  · exact h2 h

/-- `N` is recovered from its pullback. -/
private theorem mem_iff_pull (h70 : P_70.right A) (hfg : P.FG) (hP : P ≠ ⊥)
    {N : TwoSidedIdeal (endo P)} (c : endo P) :
    c ∈ N ↔ ∀ p ∈ P, ∀ q ∈ dual P, ∀ a : A, ι a = ι p * c * q → a ∈ pull P N.asIdeal := by
  have h71 : P_71.left A := P_71_left_of h70 ⟨inferInstance, ⟨inferInstance⟩⟩
  constructor
  · intro hc p hp q hq a ha
    refine mem_pull.mpr fun q' hq' p' hp' => TwoSidedIdeal.mem_asIdeal.mpr ?_
    have : qap hq' a hp' = ⟨q' * ι p, dual_mul_mem_endo hq' hp⟩ * c *
        ⟨q * ι p', dual_mul_mem_endo hq hp'⟩ := by
      apply Subtype.ext
      simp only [qap_val, Subring.coe_mul, ha, mul_assoc]
    rw [this]
    exact N.mul_mem_right _ _ (N.mul_mem_left _ _ hc)
  · intro h
    obtain ⟨n, p, q, hp, hq, hpq⟩ := exists_dualBasis h71 hfg hP
    choose a ha using fun k l => mul_mul_dual_mem c.property (hp k) (hq l)
    have hc : c = ∑ k, ∑ l, qap (hq k) (a k l) (hp l) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, qap_val, ha]
      exact (sum_sum_sandwich hpq (c : Q A)).symm
    rw [hc]
    exact sum_mem fun k _ => sum_mem fun l _ => TwoSidedIdeal.mem_asIdeal.mp
      (mem_pull.mp (h _ (hp k) _ (hq l) _ (ha k l)) _ (hq k) _ (hp l))

end Coatoms

/-- `endo P` has fewer maximal two-sided ideals than the semilocal ring `A` when `P`
is not a generator. -/
theorem ncard_coatoms_endo_lt (h70 : P_70.right A) (h24 : P_24 A) {P : Ideal A} (hfg : P.FG)
    (hP : P ≠ ⊥) (hT : trace P ≠ ⊤) :
    {N : TwoSidedIdeal (endo P) | IsCoatom N}.Finite ∧
    {N : TwoSidedIdeal (endo P) | IsCoatom N}.ncard < {M : TwoSidedIdeal A | IsCoatom M}.ncard := by
  set f : TwoSidedIdeal (endo P) → TwoSidedIdeal A := fun N => pull P N.asIdeal
  have hA := finite_coatoms h24
  have hmaps : Set.MapsTo f {N | IsCoatom N} {M | IsCoatom M} := fun N hN =>
    (pull_isCoatom h70 h24 hfg hP hN).1
  have hinj : Set.InjOn f {N | IsCoatom N} := fun N₁ _ N₂ _ h => by
    ext c
    rw [mem_iff_pull h70 hfg hP, mem_iff_pull h70 hfg hP]
    change pull P N₁.asIdeal = pull P N₂.asIdeal at h
    rw [h]
  have hTtop : (trace P).toTwoSided ≠ ⊤ := fun h => hT (by
    rw [Ideal.eq_top_iff_one, ← Ideal.mem_toTwoSided, h]; exact TwoSidedIdeal.mem_top _)
  obtain ⟨M₀, hM₀, hTM₀⟩ := exists_isCoatom_ge hTtop
  have hsub : f '' {N | IsCoatom N} ⊂ {M | IsCoatom M} := by
    refine (Set.ssubset_iff_of_subset (Set.image_subset_iff.mpr hmaps)).mpr ⟨M₀, hM₀, ?_⟩
    rintro ⟨N, hN, rfl⟩
    exact (pull_isCoatom h70 h24 hfg hP hN).2 hTM₀
  refine ⟨Set.Finite.of_finite_image (hA.subset hsub.subset) hinj, ?_⟩
  rw [← hinj.ncard_image]
  exact Set.ncard_lt_ncard hsub hA

/-! ### Descent of the bad left ideal -/

section Descent7

/-- The right ideal `J(A)`, as a left ideal of `Aᵐᵒᵖ`. -/
private def jacOp (A : Type u) [Ring A] : Ideal Aᵐᵒᵖ where
  carrier := {x | x.unop ∈ Ring.jacobson A}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, unop_add] at *; exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul] at *; exact Ideal.mul_mem_right _ _ hx

/-- `⋂ₙ J^n = J · ⋂ₙ J^n` in a right hereditary ring: expand along a dual basis of the projective
right ideal `J`, whose coordinate functionals map `J^{n+1}` into `J^n`. -/
private theorem iInf_pow_le_mul {R : Type u} [Ring R] (h70 : P_70.right R) :
    (⨅ n : ℕ, Ring.jacobson R ^ n) ≤ Ring.jacobson R * ⨅ n : ℕ, Ring.jacobson R ^ n := by
  classical
  set J := Ring.jacobson R
  have : Module.Projective Rᵐᵒᵖ (jacOp R) := h70 (jacOp R)
  obtain ⟨s, hs⟩ := Module.projective_def.mp this
  -- coordinates of an element of `J^{n+1}` lie in `J^n`
  have hcoord : ∀ n, ∀ x ∈ J * J ^ n, x ∈ J ∧ ∀ (hx : op x ∈ jacOp R) z,
      (s ⟨op x, hx⟩ z).unop ∈ J ^ n := by
    intro n x hx
    refine Submodule.mul_induction_on hx (fun j hj t ht => ⟨J.mul_mem_right t hj, fun hx z => ?_⟩)
      (fun x y hx hy => ⟨add_mem hx.1 hy.1, fun hxy z => ?_⟩)
    · have heq : (⟨op (j * t), hx⟩ : jacOp R) = op t • (⟨op j, hj⟩ : jacOp R) :=
        Subtype.ext (by simp [op_mul])
      rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul, unop_mul, unop_op]
      exact Ideal.mul_mem_left _ _ ht
    · have heq : (⟨op (x + y), hxy⟩ : jacOp R) = ⟨op x, hx.1⟩ + ⟨op y, hy.1⟩ :=
        Subtype.ext (by simp)
      rw [heq, map_add, Finsupp.add_apply, unop_add]
      exact add_mem (hx.2 _ z) (hy.2 _ z)
  intro k hk
  have hkn : ∀ n, k ∈ J ^ n := fun n => Submodule.mem_iInf _ |>.mp hk n
  have hkJ : op k ∈ jacOp R := by
    change k ∈ J; simpa [Submodule.pow_one] using hkn 1
  have hK : ∀ z, (s ⟨op k, hkJ⟩ z).unop ∈ ⨅ n : ℕ, J ^ n := fun z =>
    Submodule.mem_iInf _ |>.mpr fun n => by
      have := hkn (n + 1)
      rw [Ideal.IsTwoSided.pow_succ] at this
      exact (hcoord n k this).2 hkJ z
  have hexp : (⟨op k, hkJ⟩ : jacOp R) =
      ∑ z ∈ (s ⟨op k, hkJ⟩).support, s ⟨op k, hkJ⟩ z • z := by
    conv_lhs => rw [← hs ⟨op k, hkJ⟩]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rfl
  have hk' : k = ∑ z ∈ (s ⟨op k, hkJ⟩).support, (z : Rᵐᵒᵖ).unop * (s ⟨op k, hkJ⟩ z).unop := by
    have := congrArg (fun w : jacOp R => (w : Rᵐᵒᵖ).unop) hexp
    simp only [unop_op] at this
    refine this.trans ?_
    rw [Submodule.coe_sum, Finset.unop_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Submodule.coe_smul, smul_eq_mul, unop_mul]
  have hmem := Submodule.sum_mem (J * ⨅ n : ℕ, J ^ n)
    fun z (_ : z ∈ (s ⟨op k, hkJ⟩).support) => Ideal.mul_mem_mul z.property (hK z)
  rwa [← hk'] at hmem

/-- A semilocal counterexample `A` descends to a counterexample `endo P`, for every
nonzero finitely generated left ideal `P` (used when `P` is not a generator). -/
theorem not_P_176_endo (h70 : P_70.right A) (h24 : P_24 A) (hbad : ¬ P_176.left A)
    {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) : ¬ P_176.left (endo P) := by
  intro hC
  apply hbad
  intro U hU0
  by_contra hU
  set J := Ring.jacobson A
  set K : Ideal A := ⨅ n : ℕ, J ^ n
  have hUJ : U ≤ J • U := le_jacobson_smul_of_no_maximal h24 hU
  -- `U ≤ K`
  have hUK : U ≤ K := by
    have : ∀ n, U ≤ J ^ n := by
      intro n
      induction n with
      | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ n ih =>
        rw [Ideal.IsTwoSided.pow_succ]
        exact hUJ.trans (by rw [Ideal.smul_eq_mul]; exact Ideal.mul_mono_right ih)
    exact le_iInf this
  have hK0 : K ≠ ⊥ := fun h => hU0 (le_bot_iff.mp (h ▸ hUK))
  -- `K ≤ J (T K)`
  have hKJ : K ≤ J * K := iInf_pow_le_mul h70
  obtain ⟨m, hm⟩ := pow_jacobson_le_trace h70 hfg hP
  have hKm : ∀ n, K ≤ J ^ n * K := by
    intro n
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ, Ideal.mul_assoc]
      exact hKJ.trans (Ideal.mul_mono_right ih)
  have hKTK : K ≤ J * (trace P * K) :=
    hKJ.trans (Ideal.mul_mono_right ((hKm m).trans (Ideal.mul_mono_left hm)))
  -- the left ideal `U' = C (dual P) K P` of `C`
  let U' : Ideal (endo P) := Submodule.span (endo P)
    {c | ∃ q ∈ dual P, ∃ k ∈ K, ∃ p ∈ P, (c : Q A) = q * ι k * ι p}
  have hU'0 : U' ≠ ⊥ := by
    obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    intro h
    have hmem : qap (one_mem_dual P) k hp ∈ U' :=
      Submodule.subset_span ⟨1, one_mem_dual P, k, hk, p, hp, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    have := congrArg Subtype.val hmem
    simp only [qap_val, one_mul, ZeroMemClass.coe_zero, ← map_mul, ι_eq_zero] at this
    exact mul_ne_zero hk0 hp0 this
  set W : Ideal (endo P) := Ring.jacobson (endo P) • U'
  -- generators of `J T K` pull back into `W`
  have hgen : ∀ j ∈ J, ∀ x : A, (∃ p ∈ P, ∃ q ∈ dual P, ι x = ι p * q) → ∀ k ∈ K,
      j * x * k ∈ pull P W := by
    rintro j hj x ⟨p'', hp'', q'', hq'', hx⟩ k hk
    refine mem_pull.mpr fun q hq p hp => ?_
    have : qap hq (j * x * k) hp = qap hq j hp'' * qap hq'' k hp := by
      apply Subtype.ext
      simp only [qap_val, Subring.coe_mul, map_mul, hx]
      simp only [mul_assoc]
    rw [this]
    exact Submodule.smul_mem_smul (qap_mem_jacobson hfg hP hq hj hp'')
      (Submodule.subset_span ⟨q'', hq'', k, hk, p, hp, rfl⟩)
  have hJTK : ∀ j ∈ J, ∀ t ∈ trace P, ∀ k ∈ K, j * t * k ∈ pull P W := by
    intro j hj t ht k hk
    induction ht using Submodule.span_induction generalizing j with
    | mem x hx => exact hgen j hj x hx k hk
    | zero => simp [(pull P W).zero_mem]
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact (pull P W).add_mem (hx j hj) (hy j hj)
    | smul a x _ hx => rw [smul_eq_mul, ← mul_assoc j]; exact hx _ (J.mul_mem_right a hj)
  have hKpull : K ≤ (pull P W).asIdeal := by
    refine hKTK.trans fun y hy => TwoSidedIdeal.mem_asIdeal.mpr ?_
    refine Submodule.mul_induction_on hy (fun j hj z hz => ?_) (fun a b ha hb => add_mem ha hb)
    refine Submodule.mul_induction_on hz (fun t ht k hk => ?_) (fun a b ha hb => ?_)
    · rw [← mul_assoc]; exact hJTK j hj t ht k hk
    · rw [mul_add]; exact add_mem ha hb
  have hU'W : U' ≤ W := Submodule.span_le.mpr fun c ⟨q, hq, k, hk, p, hp, hc⟩ => by
    have : c = qap hq k hp := Subtype.ext hc
    rw [this]
    exact mem_pull.mp (TwoSidedIdeal.mem_asIdeal.mp (hKpull hk)) q hq p hp
  exact not_exists_maximal_of_le_jacobson_smul hU'W (hC U' hU'0)

end Descent7

end DartLean.HeredOre
