module

public import DartLean.Slop.Localization.LocalizationBouquet
public import DartLean.Slop.Idealization.TrivSqZeroExtComm
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.RingTheorems.T_165
public import DartLean.Slop.Rings.R_100173.Def

@[expose] public section

/-! # A uniform ring whose localization has infinite uniform dimension

`A = {f ∈ ∏_ℕ ℤ : f i ≡ f 0 (mod 2)}` (`LocBouquet.A`) is connected, but `A[1/σ]`, `σ = (2, 2, …)`,
has infinitely many orthogonal idempotents `(2δₙ)/σ`.  Let

  `E := (ℕ →₀ ℤ(2^∞)) ⧸ W`,  `W := {x : 2x = 0, Σᵢ xᵢ = 0}`,

i.e. countably many Prüfer `2`-groups amalgamated along their common socle, `f ∈ A` acting on the
`i`-th copy by `fᵢ` (`W` is `A`-stable precisely because `fᵢ ≡ f₀ mod 2`).  `E` is a faithful
`A`-module in which every nonzero element has an `A`-multiple equal to the socle generator
`m₀ = [δ₀ e₁]`, so every nonzero ideal of `R = A ⋉ E` contains `(0, m₀)`: `R` is **uniform**,
hence of uniform dimension `1` (`T_165`).  But `R[1/(σ, 0)]` has the infinitely many orthogonal
nonzero idempotents `(2δₙ, 0)/(σ, 0)`, so it is not even orthogonally finite and has infinite
uniform dimension (`T_114`).  Hence `MP_9 P_85` fails.

This is the arithmetic (`t ↦ 2`) form of the `{(fᵢ) ∈ ∏_ℕ k[t] : fᵢ(0) all equal} ⋉ E` witness,
and the `ℕ`-indexed version of `DartLean/Slop/Rings/R_100173/Def.lean`.  It refutes `MP_9 P_85`
(`not_MP_9_P_85`, `P_85/MetaRefutations.lean`).
-/

noncomputable section

namespace DartLean

namespace R_100175

open TrivSqZeroExt Pru2
open LocBouquet (A σ u u_mul_u u_mul_u_of_ne σ_pow_mul_u)

/-- `ℕ →₀ ℤ(2^∞)` (type synonym, to carry the coordinatewise `A`-action). -/
def V : Type := ℕ →₀ Pru

instance : AddCommGroup V := inferInstanceAs (AddCommGroup (ℕ →₀ Pru))

/-- View a finsupp as an element of `V`. -/
def toV (x : ℕ →₀ Pru) : V := x

/-- View an element of `V` as a finsupp. -/
def ofV (x : V) : ℕ →₀ Pru := x

instance : SMul A V := ⟨fun f x => toV (Finsupp.onFinset (ofV x).support
  (fun i => ((f : ℕ → ℤ) i) • (ofV x) i)
  (fun i h => Finsupp.mem_support_iff.mpr fun hi => h (by simp [hi])))⟩

theorem smul_apply (f : A) (x : V) (i : ℕ) : ofV (f • x) i = ((f : ℕ → ℤ) i) • ofV x i := by
  rfl

theorem ofV_add (x y : V) : ofV (x + y) = ofV x + ofV y := rfl
theorem ofV_zero : ofV (0 : V) = 0 := rfl
theorem ofV_sub (x y : V) : ofV (x - y) = ofV x - ofV y := rfl
theorem ofV_injective : Function.Injective ofV := fun _ _ h => h
theorem ofV_toV (x : ℕ →₀ Pru) : ofV (toV x) = x := rfl

theorem V_ext {x y : V} (h : ∀ i, ofV x i = ofV y i) : x = y := ofV_injective (Finsupp.ext h)

instance : Module A V where
  one_smul x := V_ext fun i => by rw [smul_apply]; simp
  mul_smul f g x := V_ext fun i => by
    rw [smul_apply, smul_apply, smul_apply, Subring.coe_mul, Pi.mul_apply, mul_smul]
  smul_zero f := V_ext fun i => by rw [smul_apply, ofV_zero]; simp
  smul_add f x y := V_ext fun i => by
    rw [smul_apply, ofV_add, ofV_add, Finsupp.add_apply, Finsupp.add_apply, smul_add, smul_apply,
      smul_apply]
  add_smul f g x := V_ext fun i => by
    rw [smul_apply, ofV_add, Finsupp.add_apply, smul_apply, smul_apply, Subring.coe_add,
      Pi.add_apply, add_smul]
  zero_smul x := V_ext fun i => by rw [smul_apply, ofV_zero]; simp

/-- The total sum `Σᵢ xᵢ ∈ ℤ(2^∞)`. -/
def tot : V →+ Pru := Finsupp.liftAddHom fun _ => AddMonoidHom.id Pru

theorem tot_single (i : ℕ) (y : Pru) : tot (toV (Finsupp.single i y)) = y := by
  change (Finsupp.liftAddHom fun _ => AddMonoidHom.id Pru) (Finsupp.single i y) = y
  rw [Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]

/-- On `2`-torsion vectors every `f ∈ A` acts as the integer `f 0`. -/
theorem smul_eq_of_two_torsion (f : A) {x : V} (hx : ∀ i, (2 : ℤ) • ofV x i = 0) :
    f • x = ((f : ℕ → ℤ) 0) • x := V_ext fun i => by
  rw [smul_apply]
  change _ = ((f : ℕ → ℤ) 0 • ofV x) i
  rw [Finsupp.smul_apply]
  have h : (2 : ℤ) ∣ (f : ℕ → ℤ) i - (f : ℕ → ℤ) 0 := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((f : ℕ → ℤ) 0) ((f : ℕ → ℤ) i) 2).mp (f.property i).symm
    exact_mod_cast this
  obtain ⟨c, hc⟩ := h
  rw [eq_comm, ← sub_eq_zero, ← sub_smul, ← neg_sub, hc, neg_smul, mul_comm, mul_smul, hx i,
    smul_zero, neg_zero]

/-- `W = {x : 2x = 0, Σᵢ xᵢ = 0}`, an `A`-submodule. -/
def W : Submodule A V where
  carrier := {x | (∀ i, (2 : ℤ) • ofV x i = 0) ∧ tot x = 0}
  add_mem' {x y} hx hy := ⟨fun i => by
    rw [ofV_add, Finsupp.add_apply, smul_add, hx.1 i, hy.1 i, add_zero], by
    rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨fun i => by rw [ofV_zero]; simp, map_zero _⟩
  smul_mem' f x hx := by
    refine ⟨fun i => by rw [smul_apply, smul_comm, hx.1 i, smul_zero], ?_⟩
    change tot (f • x) = 0
    rw [smul_eq_of_two_torsion f hx.1, map_zsmul, hx.2, smul_zero]

/-- The amalgam `E = V / W`. -/
abbrev E : Type := V ⧸ W

instance : Module Aᵐᵒᵖ E := oppositeModuleOfComm _ _
instance : IsCentralScalar A E := ⟨fun _ _ => rfl⟩

/-- The class of `y` in the `i`-th copy. -/
def ι (i : ℕ) (y : Pru) : E := Submodule.Quotient.mk (toV (Finsupp.single i y))

/-- The socle generator `m₀ = [δ₀ e₁]`. -/
def m₀ : E := ι 0 (e 1)

theorem ι_e_one (i : ℕ) : ι i (e 1) = m₀ := by
  rw [m₀, ι, ι, Submodule.Quotient.eq]
  refine ⟨fun j => ?_, ?_⟩
  · rw [ofV_sub, ofV_toV, ofV_toV, Finsupp.sub_apply, smul_sub, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp [two_smul_e_one]
  · rw [map_sub, tot_single, tot_single, sub_self]

theorem m₀_ne_zero : m₀ ≠ 0 := by
  rw [m₀, ι, Ne, Submodule.Quotient.mk_eq_zero]
  rintro ⟨-, h⟩
  rw [tot_single] at h
  exact e_one_ne_zero h

/-- `2nδᵢ ∈ A`. -/
def v (i : ℕ) (n : ℤ) : A := ⟨Pi.single i (n * 2), fun j => by
  simp only [Pi.single_apply]
  split_ifs <;> simp [show (2 : ZMod 2) = 0 from rfl]⟩

theorem v_smul_single (i : ℕ) (n : ℤ) (x : V) :
    v i n • x = toV (Finsupp.single i ((n * 2) • ofV x i)) := V_ext fun j => by
  rw [smul_apply, ofV_toV, Finsupp.single_apply]
  change (Pi.single i (n * 2) : ℕ → ℤ) j • _ = _
  rw [Pi.single_apply]
  split_ifs with h h' h'
  · subst h; rfl
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · exact zero_smul _ _

/-- Every nonzero element of `E` has an `A`-multiple equal to `m₀`. -/
theorem exists_smul_eq_m₀ {m : E} (hm : m ≠ 0) : ∃ r : A, r • m = m₀ := by
  induction m using Submodule.Quotient.induction_on with
  | H x =>
  by_cases htor : ∀ i, (2 : ℤ) • ofV x i = 0
  · -- `x` is `2`-torsion and not in `W`, so `tot x = e₁` and `[x] = m₀`.
    have htot : tot x ≠ 0 := fun h =>
      hm ((Submodule.Quotient.mk_eq_zero _).mpr ⟨htor, h⟩)
    have h2 : (2 : ℤ) • tot x = 0 := by
      rw [← map_zsmul]
      have : (2 : ℤ) • x = 0 := V_ext fun i => by
        change ((2 : ℤ) • ofV x) i = 0
        rw [Finsupp.smul_apply]; exact htor i
      rw [this, map_zero]
    have hte : tot x = e 1 := (DartLean.R_100173.two_smul_eq_zero h2).resolve_left htot
    refine ⟨1, ?_⟩
    rw [one_smul, m₀, ι, Submodule.Quotient.eq]
    refine ⟨fun j => ?_, ?_⟩
    · rw [ofV_sub, ofV_toV, Finsupp.sub_apply, smul_sub, htor j, Finsupp.single_apply]
      split_ifs <;> simp [two_smul_e_one]
    · rw [map_sub, tot_single, hte, sub_self]
  · obtain ⟨i, hi⟩ := not_forall.mp htor
    obtain ⟨n, hn⟩ := exists_smul_eq_e_one hi
    refine ⟨v i n, ?_⟩
    change Submodule.Quotient.mk (v i n • x) = m₀
    rw [v_smul_single, mul_smul, hn]
    exact ι_e_one i

/-- `R = A ⋉ E`. -/
abbrev R : Type := TrivSqZeroExt A E

theorem mul_inr (z : R) (m : E) : z * inr m = inr (z.fst • m) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, fst_inr, mul_zero, fst_inr]
  · rw [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, snd_inr]

theorem inr_m₀_ne_zero : (inr m₀ : R) ≠ 0 := fun h =>
  m₀_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h)

/-- `E` is faithful: a nonzero `f ∈ A` sends some element to `m₀`. -/
theorem exists_smul_eq_m₀_of_ne_zero {f : A} (hf : f ≠ 0) : ∃ m : E, f • m = m₀ := by
  have : ∃ i, (f : ℕ → ℤ) i ≠ 0 := by
    by_contra h
    exact hf (Subtype.ext (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩))
  obtain ⟨i, hi⟩ := this
  obtain ⟨y, hy⟩ := Pru2.divisible _ hi (e 1)
  refine ⟨ι i y, ?_⟩
  change Submodule.Quotient.mk (f • toV (Finsupp.single i y)) = m₀
  have : f • toV (Finsupp.single i y) = toV (Finsupp.single i (e 1)) := V_ext fun j => by
    rw [smul_apply, ofV_toV, ofV_toV, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hy
    · exact smul_zero _
  rw [this]
  exact ι_e_one i

/-- **Every nonzero ideal of `R` contains `(0, m₀)`.** -/
theorem inr_m₀_mem (I : Ideal R) (hI : I ≠ ⊥) : inr m₀ ∈ I := by
  obtain ⟨z, hzI, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hfz : z.fst = 0
  · have hsnd : z.snd ≠ 0 := fun h => hz (TrivSqZeroExt.ext (by rw [hfz, fst_zero])
      (by rw [h, snd_zero]))
    obtain ⟨r, hr⟩ := exists_smul_eq_m₀ hsnd
    have hzeq : z = inr z.snd := TrivSqZeroExt.ext (by rw [hfz, fst_inr]) (by rw [snd_inr])
    have : (inl r : R) * z ∈ I := I.mul_mem_left _ hzI
    rwa [hzeq, mul_inr, fst_inl, hr] at this
  · obtain ⟨m, hm⟩ := exists_smul_eq_m₀_of_ne_zero hfz
    have : z * inr m ∈ I := I.mul_mem_right _ hzI
    rwa [mul_inr, hm] at this

instance : Nontrivial R := ⟨⟨inr m₀, 0, inr_m₀_ne_zero⟩⟩

/-- **`R = A ⋉ E` is uniform.** -/
theorem P_105_left_R : P_105.left R :=
  ⟨inferInstance, fun I J hI hJ h => inr_m₀_ne_zero (by
    have : inr m₀ ∈ I ⊓ J := ⟨inr_m₀_mem I hI, inr_m₀_mem J hJ⟩
    rwa [h, Ideal.mem_bot] at this)⟩

/-- **`R` has finite (indeed unit) uniform dimension.** -/
theorem P_85_left_R : P_85.left R := T_165 P_105_left_R

/-- `s = (σ, 0)`. -/
def s : R := inl σ

/-- `T = R[1/s]`. -/
abbrev T : Type := Localization.Away s

/-- `εₙ = (2δₙ, 0)/(σ, 0)`. -/
def ε (n : ℕ) : T := IsLocalization.mk' T (inl (u n) : R) ⟨s, Submonoid.mem_powers s⟩

theorem orthogonalIdempotents_ε : OrthogonalIdempotents ε where
  idem n := by
    rw [IsIdempotentElem, ε, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    change s * (inl (u n) * inl (u n)) = (s * s) * inl (u n)
    simp only [s, ← inl_mul, u_mul_u]
    congr 1
    ring
  ortho n m h := by
    change ε n * ε m = 0
    rw [ε, ε, ← IsLocalization.mk'_mul, ← inl_mul, u_mul_u_of_ne h, inl_zero,
      IsLocalization.mk'_zero]

theorem ε_ne_zero (n : ℕ) : ε n ≠ 0 := by
  rw [ε, Ne, IsLocalization.mk'_eq_zero_iff]
  rintro ⟨⟨_, k, rfl⟩, hk⟩
  change s ^ k * inl (u n) = 0 at hk
  rw [s, inl_pow, ← inl_mul] at hk
  have h1 := congrArg TrivSqZeroExt.fst hk
  rw [fst_inl, fst_zero] at h1
  have := congrArg (fun f : A => (f : ℕ → ℤ) n) h1
  rw [σ_pow_mul_u] at this
  simp at this

theorem not_P_39_T : ¬ P_39.left T := fun h => h ⟨ε, orthogonalIdempotents_ε, ε_ne_zero⟩

instance : Nontrivial T := ⟨⟨ε 0, 0, ε_ne_zero 0⟩⟩

/-- **`T = R[1/s]` has infinite uniform dimension.** -/
theorem not_P_85_left_T : ¬ P_85.left T := fun h => not_P_39_T (T_114 (Or.inl h))

theorem localizationOf : LocalizationOf T R := ⟨Submonoid.powers s, ⟨RingEquiv.refl _⟩⟩

end R_100175

end DartLean
