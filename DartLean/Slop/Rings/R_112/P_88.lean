module

public import DartLean.Slop.ChainConditions.FirPanACC
public import DartLean.Slop.Rings.R_112.FreeAlgebraBridge
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_112.Op

@[expose] public section

/-! # `RING_000112` (`ℚ⟨a, b⟩/(a²)`) satisfies ACC on principal left and right ideals
(`PROP_000088`)

Following DaRT's sweep argument:

* `F = ℚ⟨x, y⟩` maps into `R = R_112` by `θ : x ↦ b, y ↦ ab` (`R_112.ACCP.theta`); on words this
  is the substitution `σ : x ↦ b, y ↦ ab` followed by the quotient map `piR`.
* Every reduced (`aa`-free) word is uniquely `σ w` or `σ w · a`, so `(f, g) ↦ θ f + θ g · a` is
  a bijection `F × F → R` (`theta_surj`, `theta_inj`), `F`-linear for the left `F`-module
  structure on `R` through `θ`.  Hence every `F`-submodule of `R` is free
  (`free_submodule_prod` + Cohn's theorem `FA.free_of_ideal`).
* A principal left ideal `R c = F c + F (a c)` is a `2`-generated `F`-submodule, so a chain of
  principal left ideals is a chain of `2`-generated submodules of a module all of whose
  submodules are free, which is stationary (`exists_eq_of_monotone_of_forall_free`, Cohn's
  pan-ACC, P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, New Mathematical Monographs 3 (2006) Theorem 2.2.3).

The right side follows by word reversal `R_112.revEquiv`. -/

namespace DartLean

namespace R_112.ACCP

open R_112 R_112

/-! ### The substitution `x ↦ b, y ↦ ab` on words -/

/-- The image of a letter of `F = ℚ⟨x, y⟩` (`0 = x`, `1 = y`) as an `R_112`-word
(`0 = a`, `1 = b`): `x ↦ b`, `y ↦ ab`. -/
def blk (i : Fin 2) : Word := if i = 0 then [1] else [0, 1]

/-- The substitution on lists. -/
def sub (l : Word) : Word := l.flatMap blk

@[simp] theorem sub_nil : sub [] = [] := rfl

@[simp] theorem sub_cons (i : Fin 2) (l : Word) : sub (i :: l) = blk i ++ sub l := by
  simp [sub, List.flatMap_cons]

theorem blk_append_inj {i j : Fin 2} {s t : Word} (h : blk i ++ s = blk j ++ t) :
    i = j ∧ s = t := by
  fin_cases i <;> fin_cases j <;> simp_all [blk]

theorem blk_append_ne_nil (i : Fin 2) (s : Word) : blk i ++ s ≠ [] := by
  fin_cases i <;> simp [blk]

theorem sub_injective : Function.Injective sub := by
  intro l
  induction l with
  | nil =>
      intro l' h
      cases l' with
      | nil => rfl
      | cons j l' => exact absurd h.symm (blk_append_ne_nil j _)
  | cons i l ih =>
      intro l' h
      cases l' with
      | nil => exact absurd h (blk_append_ne_nil i _)
      | cons j l' =>
          obtain ⟨rfl, h'⟩ := blk_append_inj h
          rw [ih h']

theorem reduced_sub_append (l : Word) {t : Word} (ht : Reduced t) : Reduced (sub l ++ t) := by
  induction l with
  | nil => simpa using ht
  | cons i l ih =>
      fin_cases i
      · simpa [blk] using reduced_cons_one ih
      · simpa [blk] using reduced_cons_zero (reduced_cons_one ih) (by simp)

theorem reduced_sub (l : Word) : Reduced (sub l) := by
  simpa using reduced_sub_append l reduced_nil

theorem reduced_sub_a (l : Word) : Reduced (sub l ++ [0]) :=
  reduced_sub_append l (List.isChain_singleton 0)

theorem sub_eq_nil_or_getLast? (l : Word) : sub l = [] ∨ (sub l).getLast? = some 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
      right
      rcases ih with h | h
      · rw [sub_cons, h, List.append_nil]
        fin_cases i <;> rfl
      · rw [sub_cons, List.getLast?_append, h]
        rfl

theorem sub_append_a_ne (l l' : Word) : sub l ++ [0] ≠ sub l' := by
  intro h
  have h0 : (sub l').getLast? = some 0 := by rw [← h, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
  rcases sub_eq_nil_or_getLast? l' with h1 | h1
  · simp [h1] at h0
  · rw [h1] at h0
    exact absurd (Option.some_injective _ h0) (by decide)

/-! ### The substitution as a monoid map and `θ : F → R_112` -/

/-- `σ : x ↦ b, y ↦ ab` on the free monoid. -/
def σ : FreeMonoid (Fin 2) →* FreeMonoid (Fin 2) :=
  FreeMonoid.lift fun i => FreeMonoid.ofList (blk i)

theorem toList_σ (w : FreeMonoid (Fin 2)) : (σ w).toList = sub w.toList := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul x xs ih =>
      rw [map_mul, FreeMonoid.toList_mul, ih, σ, FreeMonoid.lift_eval_of,
        FreeMonoid.toList_ofList, FreeMonoid.toList_mul, FreeMonoid.toList_of]
      rfl

theorem σ_injective : Function.Injective σ := fun _ _ h =>
  FreeMonoid.ext (sub_injective (by rw [← toList_σ, ← toList_σ, h]))

/-- `τ w = σ w · a`. -/
def τ (w : FreeMonoid (Fin 2)) : FreeMonoid (Fin 2) := σ w * FreeMonoid.of 0

theorem toList_τ (w : FreeMonoid (Fin 2)) : (τ w).toList = sub w.toList ++ [0] := by
  rw [τ, FreeMonoid.toList_mul, toList_σ, FreeMonoid.toList_of]

theorem τ_injective : Function.Injective τ := fun _ _ h =>
  σ_injective (mul_right_cancel h)

theorem τ_ne_σ (u v : FreeMonoid (Fin 2)) : τ u ≠ σ v := fun h =>
  sub_append_a_ne u.toList v.toList (by rw [← toList_τ, ← toList_σ, h])

/-- `θ : F = ℚ⟨x, y⟩ → R_112`, `x ↦ b`, `y ↦ ab`. -/
noncomputable def theta : FAQ →ₐ[ℚ] R_112 :=
  piR.comp (MonoidAlgebra.mapDomainAlgHom ℚ ℚ σ)

theorem theta_apply (f : FAQ) : theta f = piR (MonoidAlgebra.mapDomain σ f) := rfl

theorem theta_single (w : FreeMonoid (Fin 2)) (c : ℚ) :
    theta (MonoidAlgebra.single w c) = c • R_112.mk (mon (sub w.toList)) := by
  rw [theta_apply, MonoidAlgebra.mapDomain_single, piR_single, toList_σ]

/-- `θ x = b`. -/
theorem theta_x : theta (MonoidAlgebra.single (FreeMonoid.of 0) 1) = b := by
  rw [theta_single, one_smul]
  simp [blk, mon, b, R_112.B0]

/-- `θ y = a b`. -/
theorem theta_y : theta (MonoidAlgebra.single (FreeMonoid.of 1) 1) = a * b := by
  rw [theta_single, one_smul]
  simp [blk, mon, a, b, R_112.A0, R_112.B0]

theorem piR_single_a : piR (MonoidAlgebra.single (FreeMonoid.of 0) 1) = a := by
  rw [piR_single, one_smul]
  simp [mon, a, R_112.A0]

theorem mapDomain_mul_a (g : FAQ) :
    MonoidAlgebra.mapDomain σ g * MonoidAlgebra.single (FreeMonoid.of 0) 1
      = MonoidAlgebra.mapDomain τ g := by
  induction g using MonoidAlgebra.induction_on with
  | of m => simp [τ]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, add_mul, hx, hy, MonoidAlgebra.mapDomain_add]
  | smul r x hx =>
      rw [MonoidAlgebra.mapDomain_smul, smul_mul_assoc, hx, MonoidAlgebra.mapDomain_smul]

theorem theta_add_mul_a (f g : FAQ) :
    theta f + theta g * a
      = piR (MonoidAlgebra.mapDomain σ f + MonoidAlgebra.mapDomain τ g) := by
  rw [map_add, theta_apply, theta_apply, ← piR_single_a, ← map_mul, mapDomain_mul_a]

/-! ### `(f, g) ↦ θ f + θ g · a` is injective -/

theorem theta_inj {f g : FAQ} (h : theta f + theta g * a = 0) : f = 0 ∧ g = 0 := by
  classical
  rw [theta_add_mul_a] at h
  set T := MonoidAlgebra.mapDomain σ f + MonoidAlgebra.mapDomain τ g with hT
  have hcoeff : T.coeff = Finsupp.mapDomain σ f.coeff + Finsupp.mapDomain τ g.coeff := rfl
  have hred : ∀ u ∈ T.coeff.support, Reduced (FreeMonoid.toList u) := by
    intro u hu
    rw [hcoeff] at hu
    rcases Finset.mem_union.1 (Finsupp.support_add hu) with hu | hu
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hu)
      rw [toList_σ]
      exact reduced_sub _
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hu)
      rw [toList_τ]
      exact reduced_sub_a _
  have hT0 : T = 0 := eq_zero_of_piR_eq_zero hred h
  have hc : T.coeff = 0 := by rw [hT0]; rfl
  rw [hcoeff] at hc
  constructor
  · refine MonoidAlgebra.coeff_injective (Finsupp.ext fun w => ?_)
    have := congrArg (fun F => F (σ w)) hc
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.mapDomain_apply_of_injective σ_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (show σ w ∉ Set.range τ from
        fun ⟨v, hv⟩ => τ_ne_σ v w hv), add_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this
  · refine MonoidAlgebra.coeff_injective (Finsupp.ext fun w => ?_)
    have := congrArg (fun F => F (τ w)) hc
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.mapDomain_apply_of_injective τ_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (show τ w ∉ Set.range σ from
        fun ⟨v, hv⟩ => τ_ne_σ w v hv.symm), zero_add, Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this

/-! ### `(f, g) ↦ θ f + θ g · a` is surjective -/

/-- `r` lies in `θ F + θ F · a`. -/
def InImg (r : R_112) : Prop := ∃ f g : FAQ, r = theta f + theta g * a

theorem inImg_add {r s : R_112} (hr : InImg r) (hs : InImg s) : InImg (r + s) := by
  obtain ⟨f, g, rfl⟩ := hr
  obtain ⟨f', g', rfl⟩ := hs
  exact ⟨f + f', g + g', by rw [map_add, map_add, add_mul]; abel⟩

theorem inImg_smul (c : ℚ) {r : R_112} (hr : InImg r) : InImg (c • r) := by
  obtain ⟨f, g, rfl⟩ := hr
  exact ⟨c • f, c • g, by rw [map_smul, map_smul, smul_add, smul_mul_assoc]⟩

/-- `a · θ f ∈ θ F + θ F · a`. -/
theorem a_mul_theta (f : FAQ) : ∃ h c : FAQ, a * theta f = theta h + theta c * a := by
  induction f using MonoidAlgebra.induction_on with
  | of m =>
      induction m using FreeMonoid.inductionOn' with
      | one => exact ⟨0, 1, by simp [← MonoidAlgebra.one_def]⟩
      | of_mul x xs _ =>
          have hsplit : MonoidAlgebra.of ℚ (FreeMonoid (Fin 2)) (FreeMonoid.of x * xs)
              = MonoidAlgebra.single (FreeMonoid.of x) 1
                * MonoidAlgebra.single xs 1 := by simp
          rw [hsplit, map_mul]
          fin_cases x
          · refine ⟨MonoidAlgebra.single (FreeMonoid.of 1) 1 * MonoidAlgebra.single xs 1, 0, ?_⟩
            rw [map_zero, zero_mul, add_zero, map_mul, theta_y]
            simp only [Fin.zero_eta, Fin.isValue]
            rw [theta_x, mul_assoc]
          · refine ⟨0, 0, ?_⟩
            simp only [Fin.mk_one, Fin.isValue]
            rw [theta_y, map_zero, zero_mul, add_zero, ← mul_assoc, ← mul_assoc, a_mul_a,
              zero_mul, zero_mul]
  | add x y hx hy =>
      obtain ⟨h, c, hhc⟩ := hx
      obtain ⟨h', c', hhc'⟩ := hy
      exact ⟨h + h', c + c', by rw [map_add, mul_add, hhc, hhc', map_add, map_add, add_mul]; abel⟩
  | smul r x hx =>
      obtain ⟨h, c, hhc⟩ := hx
      exact ⟨r • h, r • c, by
        rw [map_smul, mul_smul_comm, hhc, map_smul, map_smul, smul_add, smul_mul_assoc]⟩

theorem inImg_a_mul {r : R_112} (hr : InImg r) : InImg (a * r) := by
  obtain ⟨f, g, rfl⟩ := hr
  obtain ⟨h, c, hhc⟩ := a_mul_theta f
  obtain ⟨h', c', hhc'⟩ := a_mul_theta g
  refine ⟨h, c + h', ?_⟩
  rw [mul_add, hhc, ← mul_assoc, hhc', add_mul, mul_assoc (theta c'), a_mul_a, mul_zero,
    add_zero, map_add, add_mul, add_assoc]

theorem inImg_b_mul {r : R_112} (hr : InImg r) : InImg (b * r) := by
  obtain ⟨f, g, rfl⟩ := hr
  let X : FAQ := MonoidAlgebra.single (FreeMonoid.of 0) 1
  refine ⟨X * f, X * g, ?_⟩
  rw [map_mul, map_mul, theta_x, mul_add, mul_assoc]

theorem inImg (r : R_112) : InImg r := by
  have key : ∀ z : R_112Free, ∀ s, InImg s → InImg (R_112.mk z * s) := by
    intro z
    induction z using FreeAlgebra.induction with
    | grade0 c =>
        intro s hs
        rw [AlgHom.commutes, ← Algebra.smul_def]
        exact inImg_smul c hs
    | grade1 i =>
        intro s hs
        fin_cases i
        · exact inImg_a_mul hs
        · exact inImg_b_mul hs
    | mul p q hp hq =>
        intro s hs
        rw [map_mul, mul_assoc]
        exact hp _ (hq s hs)
    | add p q hp hq =>
        intro s hs
        rw [map_add, add_mul]
        exact inImg_add (hp s hs) (hq s hs)
  obtain ⟨z, rfl⟩ := R_112.mk_surjective r
  have h1 : InImg 1 := ⟨1, 0, by simp⟩
  simpa using key z 1 h1

/-! ### `R_112` as a left `F`-module through `θ` -/

/-- The left `F`-module structure on `R_112` through `θ`: `f • r = θ f * r`. -/
@[instance_reducible]
noncomputable def modF : Module FAQ R_112 := Module.compHom R_112 theta.toRingHom

section FModule

attribute [local instance] modF

theorem smul_def (f : FAQ) (r : R_112) : f • r = theta f * r := rfl

theorem isScalarTower : IsScalarTower FAQ R_112 R_112 :=
  ⟨fun f r s => by rw [smul_def, smul_def, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

attribute [local instance] isScalarTower

/-- `(f, g) ↦ θ f + θ g · a`, an `F`-linear bijection `F × F → R_112`. -/
noncomputable def psiL : (FAQ × FAQ) →ₗ[FAQ] R_112 where
  toFun p := theta p.1 + theta p.2 * a
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
    abel
  map_smul' h p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, RingHom.id_apply, smul_def,
      mul_add, mul_assoc]

theorem psiL_bijective : Function.Bijective psiL :=
  ⟨(injective_iff_map_eq_zero psiL).2 fun p hp => Prod.ext (theta_inj hp).1 (theta_inj hp).2,
    fun r => by
      obtain ⟨f, g, rfl⟩ := inImg r
      exact ⟨(f, g), rfl⟩⟩

/-- Every `F`-submodule of `R_112` is free (`R_112 ≅ F × F`, and `F` is a fir). -/
theorem free_submodule (N : Submodule FAQ R_112) : Module.Free FAQ N := by
  let e := LinearEquiv.ofBijective psiL psiL_bijective
  have := free_submodule_prod (M := FAQ) FA.free_of_ideal FA.free_of_ideal
    (N.comap e.toLinearMap)
  exact Module.Free.of_equiv
    (e.ofSubmodules _ _ (Submodule.map_comap_eq_of_surjective e.surjective N))

/-- A principal left ideal `R c` is the `F`-span of `c` and `a c`. -/
theorem restrictScalars_span_singleton (c : R_112) :
    (Ideal.span {c} : Ideal R_112).restrictScalars FAQ
      = Submodule.span FAQ (Set.range ![c, a * c]) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    obtain ⟨f, g, rfl⟩ := inImg r
    have : (theta f + theta g * a) * c = f • c + g • (a * c) := by
      rw [smul_def, smul_def, add_mul, mul_assoc]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Ideal.mem_span_singleton_self c
    · exact Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self c)

end FModule

end R_112.ACCP

open R_112.ACCP R_112 in
/-- **`RING_000112` satisfies ACC on principal left ideals.** -/
@[dart_ring_property]
theorem P_88_left_R_112 : P_88.left R_112 := by
  let _ := modF
  have := isScalarTower
  have := FA.rankCondition_fa (K := ℚ) (σ := Fin 2)
  change WellFoundedGT {I : Ideal R_112 // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro I
  let N : ℕ →o Submodule FAQ R_112 :=
    ⟨fun n => (I n).val.restrictScalars FAQ, fun _ _ h _ hx => I.monotone h hx⟩
  have hN : ∀ n, ∃ v : Fin 2 → R_112, N n = Submodule.span FAQ (Set.range v) := by
    intro n
    obtain ⟨c, hc⟩ := (I n).property.principal
    refine ⟨![c, R_112.a * c], ?_⟩
    change (I n).val.restrictScalars FAQ = _
    rw [hc]
    exact restrictScalars_span_singleton c
  obtain ⟨n, hn⟩ := exists_eq_of_monotone_of_forall_free free_submodule 2 N hN
  exact ⟨n, fun k hk => Subtype.ext (Submodule.restrictScalars_injective FAQ _ _ (hn k hk))⟩

/-- **`RING_000112` satisfies ACC on principal right ideals** (word reversal). -/
@[dart_ring_property]
theorem P_88_right_R_112 : P_88.right R_112 :=
  P_88.well_defined R_112.revEquiv P_88_left_R_112

end DartLean
