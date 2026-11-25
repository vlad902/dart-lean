module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Radicals.JacobsonQuotient
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingTheorems.T_458

@[expose] public section

/-! # Compatible representatives for annihilator filtrations

A sequence compatible modulo the right annihilators of an ascending chain of two-sided ideals
defines a left-linear map on their union. In a left self-injective ring this map extends to a
right multiplier, which represents the whole sequence. For the left annihilators of radical
powers, the resulting Hausdorff quotient of a semiperfect ring has open radical.
-/

namespace DartLean.PerfectSelfInjective

variable (R : Type*) [Ring R]

/-- The left annihilator of the corresponding power of the Jacobson radical. -/
def leftLayer (n : ℕ) : Ideal R := leftAnnihilator ((Ring.jacobson R ^ n : Ideal R) : Set R)

theorem mem_leftLayer {n : ℕ} {x : R} :
    x ∈ leftLayer R n ↔ ∀ y ∈ Ring.jacobson R ^ n, x * y = 0 := Iff.rfl

instance (n : ℕ) : (leftLayer R n).IsTwoSided :=
  ⟨fun {x} a hx y hy => by
    rw [mul_assoc]
    exact hx _ ((Ring.jacobson R ^ n).mul_mem_left a hy)⟩

theorem leftLayer_monotone : Monotone (leftLayer R) :=
  fun _ _ h _ hx y hy => hx y (Ideal.pow_le_pow_right h hy)

/-- The right annihilators of the ascending left annihilator layers. -/
def filtration (n : ℕ) : Ideal R := rightAnnihilatorIdeal (leftLayer R n)

theorem mem_filtration {n : ℕ} {x : R} :
    x ∈ filtration R n ↔ ∀ y ∈ leftLayer R n, y * x = 0 := Iff.rfl

instance (n : ℕ) : (filtration R n).IsTwoSided :=
  ⟨fun {x} a hx y hy => by rw [← mul_assoc, hx y hy, zero_mul]⟩

theorem filtration_antitone : Antitone (filtration R) :=
  fun _ _ h _ hx y hy => hx y (leftLayer_monotone R h hy)

theorem pow_le_filtration (n : ℕ) : Ring.jacobson R ^ n ≤ filtration R n :=
  fun x hx _ hy => hy x hx

/-- The intersection of all filtration ideals. -/
def base : Ideal R := ⨅ n, filtration R n

instance : (base R).IsTwoSided := ⟨fun {_} a hx => (Submodule.mem_iInf _).mpr
  fun n => (filtration R n).mul_mem_right a ((Submodule.mem_iInf _).mp hx n)⟩

theorem base_le_filtration (n : ℕ) : base R ≤ filtration R n := iInf_le _ n

variable {R}

theorem exists_compatible_representative (hsi : P_80.left R) (a : ℕ → R)
    (h : ∀ n, a (n + 1) - a n ∈ filtration R n) :
    ∃ x, ∀ n, x - a n ∈ filtration R n := by
  classical
  have hsub (n m : ℕ) (hnm : n ≤ m) : a m - a n ∈ filtration R n := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      rw [show a (m + 1) - a n = (a (m + 1) - a m) + (a m - a n) by abel]
      exact add_mem (filtration_antitone R hnm (h m)) ih
  let S : Ideal R := ⨆ n, leftLayer R n
  have hS (y : S) : ∃ n, (y : R) ∈ leftLayer R n :=
    (Submodule.mem_iSup_of_directed _ (leftLayer_monotone R).directed_le).mp y.property
  choose stage hstage using hS
  let f : S → R := fun y => (y : R) * a (stage y)
  have hf (y : S) (n : ℕ) (hy : (y : R) ∈ leftLayer R n) : f y = (y : R) * a n := by
    have key (i j : ℕ) (hij : i ≤ j) (hi : (y : R) ∈ leftLayer R i) :
        (y : R) * a j = (y : R) * a i := by
      have hh := hsub i j hij y hi
      rwa [mul_sub, sub_eq_zero] at hh
    rcases le_total (stage y) n with hle | hle
    · exact (key _ _ hle (hstage y)).symm
    · exact key _ _ hle hy
  let g : S →ₗ[R] R :=
    { toFun := f
      map_add' := fun x y => by
        let n := max (stage x) (stage y)
        have hx := leftLayer_monotone R (le_max_left (stage x) (stage y)) (hstage x)
        have hy := leftLayer_monotone R (le_max_right (stage x) (stage y)) (hstage y)
        rw [hf (x+y) n (add_mem hx hy), hf x n hx, hf y n hy]
        exact add_mul _ _ _
      map_smul' := fun c y => by
        rw [hf (c • y) (stage y) ((leftLayer R (stage y)).smul_mem c (hstage y))]
        exact mul_assoc _ _ _ }
  have hi : Module.Injective R R := hsi
  obtain ⟨G, hG⟩ := hi.out S.subtype S.subtype_injective g
  refine ⟨G 1, fun n y hy => ?_⟩
  let z : S := ⟨y, le_iSup (leftLayer R) n hy⟩
  have hGy : G y = y * G 1 := by
    simpa only [smul_eq_mul, mul_one] using G.map_smul y 1
  have heq := (hG z).trans (hf z n hy)
  change G y = y * a n at heq
  rw [mul_sub, ← hGy, heq, sub_self]

/-- In a semiperfect ring, the radical plus the intersection contains a filtration ideal. -/
theorem exists_filtration_le_sup_jacobson (hsp : P_25 R) :
    ∃ n, filtration R n ≤ Ring.jacobson R ⊔ base R := by
  let J := Ring.jacobson R
  let π := Ideal.Quotient.mk J
  let D (n : ℕ) := Ideal.map π (filtration R n)
  have : IsArtinianRing (R ⧸ J) := hsp.1
  have : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition
    (f := D) (fun _ _ h => Ideal.map_mono (filtration_antitone R h))
  obtain ⟨E, hE⟩ := exists_isCompl (D N)
  obtain ⟨b, hb, hbD, hbE⟩ := exists_idempotent_of_isCompl hE
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨e, he, heπ⟩ := hsp.2 d (hd.symm ▸ hb)
  have heπ' : π e = b := heπ.trans hd
  have heC : e ∈ base R := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    let m := max n N
    have hbDm : b ∈ D m := hN m (le_max_right n N) ▸ hbD
    obtain ⟨v, hv, hvπ⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hbDm
    have hj : e - v ∈ J := Ideal.Quotient.eq.mp (heπ'.trans hvπ.symm)
    obtain ⟨u, hu⟩ := (isUnit_one_sub_of_mem_jacobson ((J).mul_mem_left e hj)).exists_right_inv
    have heu : e * (1 - e * (e - v)) = e * v := by
      rw [mul_sub, mul_one, ← mul_assoc, he.eq, mul_sub, he.eq, sub_sub_cancel]
    apply filtration_antitone R (le_max_left n N)
    have hm := (filtration R m).mul_mem_right u ((filtration R m).mul_mem_left e hv)
    rwa [← heu, mul_assoc, hu, mul_one] at hm
  refine ⟨N, fun a ha => ?_⟩
  have haπ : π a ∈ D N := Ideal.mem_map_of_mem π ha
  have hfix : π a * b = π a := by
    have hh : π a * (1 - b) ∈ D N ⊓ E := by
      exact ⟨(D N).mul_mem_right _ haπ, E.mul_mem_left _ hbE⟩
    rw [hE.inf_eq_bot, Submodule.mem_bot, mul_sub, mul_one, sub_eq_zero] at hh
    exact hh.symm
  have haj : a - a * e ∈ J := Ideal.Quotient.eq.mp (by rw [map_mul, heπ', hfix])
  exact Submodule.mem_sup.mpr
    ⟨a - a * e, haj, a * e, (base R).mul_mem_left a heC, sub_add_cancel _ _⟩

variable (R)

/-- The Hausdorff quotient for the annihilator filtration. -/
abbrev Quotient := R ⧸ base R

/-- The quotient filtration. -/
def quotFiltration (n : ℕ) : Ideal (Quotient R) :=
  Ideal.map (Ideal.Quotient.mk (base R)) (filtration R n)

instance (n : ℕ) : (quotFiltration R n).IsTwoSided :=
  inferInstanceAs (Ideal.map (Ideal.Quotient.mk (base R)) (filtration R n)).IsTwoSided

theorem quotFiltration_antitone : Antitone (quotFiltration R) :=
  fun _ _ h => Ideal.map_mono (filtration_antitone R h)

variable {R}

theorem mk_mem_quotFiltration {n : ℕ} {x : R} :
    Ideal.Quotient.mk (base R) x ∈ quotFiltration R n ↔ x ∈ filtration R n := by
  change x ∈ Ideal.comap _ (Ideal.map _ (filtration R n)) ↔ _
  rw [Ideal.comap_map_mk (base_le_filtration R n)]

theorem quotFiltration_iInf_eq_bot : (⨅ n, quotFiltration R n) = ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply (Submodule.mem_bot _).mpr
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Submodule.mem_iInf _).mpr
    fun n => mk_mem_quotFiltration.mp ((Submodule.mem_iInf _).mp hy n))

theorem jacobson_quotient_eq_map (hsl : P_24 R) :
    Ring.jacobson (Quotient R) = Ideal.map (Ideal.Quotient.mk (base R)) (Ring.jacobson R) := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := hsl
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  let π := Ideal.Quotient.mk (base R)
  have : RingHomSurjective π := ⟨Ideal.Quotient.mk_surjective⟩
  exact JacobsonQuotient.jacobson_eq_map π

theorem pow_jacobson_le_quotFiltration (hsl : P_24 R) (n : ℕ) :
    Ring.jacobson (Quotient R) ^ n ≤ quotFiltration R n := by
  rw [jacobson_quotient_eq_map hsl, ← Ideal.map_pow_of_surjective _ Ideal.Quotient.mk_surjective]
  exact Ideal.map_mono (pow_le_filtration R n)

theorem exists_quotFiltration_le_jacobson (hsp : P_25 R) :
    ∃ n, quotFiltration R n ≤ Ring.jacobson (Quotient R) := by
  obtain ⟨n, hn⟩ := exists_filtration_le_sup_jacobson hsp
  refine ⟨n, ?_⟩
  rw [jacobson_quotient_eq_map hsp.1]
  apply Ideal.map_le_iff_le_comap.mpr
  simpa [Ideal.comap_map_quotientMk, sup_comm] using hn

theorem exists_compatible_quotient_representative (hsi : P_80.left R) (a : ℕ → Quotient R)
    (h : ∀ n, a (n + 1) - a n ∈ quotFiltration R n) :
    ∃ x, ∀ n, x - a n ∈ quotFiltration R n := by
  choose c hc using fun n => Ideal.Quotient.mk_surjective (I := base R) (a n)
  obtain ⟨x, hx⟩ := exists_compatible_representative hsi c fun n =>
    mk_mem_quotFiltration.mp (by rw [map_sub, hc, hc]; exact h n)
  refine ⟨Ideal.Quotient.mk (base R) x, fun n => ?_⟩
  have hh := mk_mem_quotFiltration.mpr (hx n)
  rwa [map_sub, hc] at hh

end DartLean.PerfectSelfInjective
