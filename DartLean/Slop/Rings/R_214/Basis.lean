module

public import DartLean.Slop.Rings.R_214.Separation
public import Mathlib.Tactic.LinearCombination
public import DartLean.Slop.Divisibility.ACCPOrder

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! ### `RING_000214` has a pair of zero divisors (`PROP_000008` fails)

DaRT records `has_on_left = false` / `has_on_right = false` for `PROP_000008` on `RING_000214`.
The defining relation `x₂(x₁ − x₂) = 0` is a pair of zero-divisors as soon as both factors
survive, and they do:

* the localization map `S = R_214Base → R_214` is *injective*, because every `s ∉ 𝔪` is a
  nonzerodivisor of `S` (`mem_pow_ker_of_mul_mem` turns `s·z = 0` into `z ∈ 𝔪ⁿ` for every `n`,
  and `R_214.sep_base` then gives `z = 0`) — this is Heinzer–Lantz's fact (1);
* upstairs `X₂ ∉ I_214` and `X₁ − X₂ ∉ I_214`, because `I_214` is generated in total degree `2`
  and therefore contains no polynomial with a degree-`1` monomial
  (`R_214.I_214_le_lowDegIdeal`).
-/

namespace R_214

variable (prm : R_214.Param.{u})

/-- `I_214` is generated in total degree `2`, so all its monomials have total degree `≥ 2`. -/
theorem I_214_le_lowDegIdeal : I_214 prm ≤ lowDegIdeal ℕ+ prm.K 2 := by
  rw [I_214, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  have hX : ∀ i : ℕ+, (X i : R_214Poly prm) ∈ lowDegIdeal ℕ+ prm.K 1 :=
    fun i => span_X_le_lowDegIdeal (Ideal.subset_span ⟨i, rfl⟩)
  have h2 : (X (n + 1) : R_214Poly prm) * (X n - X (n + 1))
      ∈ lowDegIdeal ℕ+ prm.K 1 * lowDegIdeal ℕ+ prm.K 1 :=
    Ideal.mul_mem_mul (hX _) (Ideal.sub_mem _ (hX _) (hX _))
  exact lowDegIdeal_mul_le 1 1 h2

/-- A degree-one polynomial is not in `I_214`. -/
theorem notMem_I_214_of_degree_one {F : R_214Poly prm} {d : ℕ+ →₀ ℕ} (hd : F.coeff d ≠ 0)
    (hdeg : d.degree = 1) : F ∉ I_214 prm := by
  intro hF
  have := I_214_le_lowDegIdeal prm hF d (MvPolynomial.mem_support_iff.mpr hd)
  omega

/-- Heinzer–Lantz's fact (1): elements outside `𝔪` are nonzerodivisors of `S`. -/
theorem primeCompl_le_nonZeroDivisors :
    (m_214 prm).primeCompl ≤ nonZeroDivisors (R_214Base prm) := by
  intro s hs
  have hev : ev_214 prm s ≠ 0 := by
    intro h
    exact hs (by rw [m_214_eq_ker]; exact RingHom.mem_ker.mpr h)
  have key : ∀ z : R_214Base prm, s * z = 0 → z = 0 := by
    intro z hz
    refine sep_base prm z fun n => ?_
    rw [m_214_eq_ker]
    refine mem_pow_ker_of_mul_mem (ev_214 prm) ((π_214 prm).comp (C : prm.K →+* R_214Poly prm))
      (fun c => by simp) hev z n ?_
    rw [hz]
    exact Ideal.zero_mem _
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

/-- The localization map `S → R_214` is injective. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (R_214Base prm) (R_214 prm)) :=
  IsLocalization.injective (M := (m_214 prm).primeCompl) _ (primeCompl_le_nonZeroDivisors prm)

/-- `x₂ ≠ 0` in `R_214`. -/
theorem x_two_ne_zero : algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 2) ≠ 0 := by
  intro h
  have hx : x_214 prm 2 = 0 := algebraMap_injective prm (by rw [h, map_zero])
  refine notMem_I_214_of_degree_one prm (F := (X 2 : R_214Poly prm)) (d := Finsupp.single 2 1)
    ?_ (by simp) ((Ideal.Quotient.eq_zero_iff_mem).mp hx)
  simp

/-- `x₁ − x₂ ≠ 0` in `R_214`. -/
theorem x_one_sub_x_two_ne_zero :
    algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 1 - x_214 prm 2) ≠ 0 := by
  intro h
  have hx : x_214 prm 1 - x_214 prm 2 = 0 :=
    algebraMap_injective prm (by rw [h, map_zero])
  have hmem : (X 1 - X 2 : R_214Poly prm) ∈ I_214 prm := by
    refine (Ideal.Quotient.eq_zero_iff_mem).mp ?_
    change π_214 prm (X 1 - X 2) = 0
    rw [map_sub]
    exact hx
  refine notMem_I_214_of_degree_one prm (F := (X 1 - X 2 : R_214Poly prm))
    (d := Finsupp.single 1 1) ?_ (by simp) hmem
  have h12 : (Finsupp.single (2 : ℕ+) 1) ≠ (Finsupp.single (1 : ℕ+) 1) := by
    intro hcon
    have := congrArg (fun f => f (1 : ℕ+)) hcon
    simp at this
  simp [MvPolynomial.coeff_X, h12]

end R_214

/-! # The monomial `K`-basis of `RING_000214`'s base ring

Heinzer–Lantz: `S = K[X₁, X₂, …]/(Xₙ(Xₙ₋₁ − Xₙ))` has the `K`-basis `x₁ᵉ x_F`, `F` a finite set of
indices `≥ 2`.  We index variables from `0` (`xs i = x_{i+1}`), so a basis element is a pair
`b = (e, F) : ℕ × Finset ℕ` (`0 ∉ F` for the ones that occur) standing for `x₁ᵉ ∏_{i ∈ F} xs i`.

Multiplying a basis element by `xs i` is again a basis element, `ins i b`: since `xs i² = xs (i-1)
xs i`, the new factor "parks" at the largest free slot `≤ i` (slot `0`, i.e. `x₁`, is never full).
`ins` is left-commutative (`ins_comm`), so a monomial `X^a` has a well-defined normal form `NF a`,
and `Φ : K[X] → K^(ℕ × Finset ℕ)`, `X^a ↦ single (NF a) 1` kills the defining ideal.  Conversely
`Ψ (single b c) = c · mono b` satisfies `Ψ ∘ Φ = π`.  Hence `π F = 0 ↔ Φ F = 0`
(`π_eq_zero_iff`): this is the computational interface used for all non-vanishing statements about
`R_214`.  A first consequence: `x₁` is a nonzerodivisor (`mul_x_one_eq_zero`). -/

namespace R_214

/-! ### The combinatorics of parking -/

/-- A basis index `(e, F)` of `S`: `x₁ᵉ ∏_{i ∈ F} x_{i+1}`. -/
abbrev Bx := ℕ × Finset ℕ

/-- Multiplication of the basis element `b` by `x_{i+1}`. -/
def ins : ℕ → Bx → Bx
  | 0, b => (b.1 + 1, b.2)
  | i + 1, b => if i + 1 ∈ b.2 then ins i b else (b.1, insert (i + 1) b.2)

theorem ins_zero (b : Bx) : ins 0 b = (b.1 + 1, b.2) := rfl

theorem ins_succ_of_mem {i : ℕ} {b : Bx} (h : i + 1 ∈ b.2) : ins (i + 1) b = ins i b := by
  simp [ins, h]

theorem ins_succ_of_notMem {i : ℕ} {b : Bx} (h : i + 1 ∉ b.2) :
    ins (i + 1) b = (b.1, insert (i + 1) b.2) := by
  simp [ins, h]

theorem ins_shift (i : ℕ) (e d : ℕ) (F : Finset ℕ) :
    ins i (e + d, F) = ((ins i (e, F)).1 + d, (ins i (e, F)).2) := by
  induction i with
  | zero => simp only [ins_zero, Prod.mk.injEq, and_true]; omega
  | succ i ih =>
    by_cases h : i + 1 ∈ F
    · rw [ins_succ_of_mem (b := (e + d, F)) h, ins_succ_of_mem (b := (e, F)) h, ih]
    · rw [ins_succ_of_notMem (b := (e + d, F)) h, ins_succ_of_notMem (b := (e, F)) h]

theorem subset_ins (i : ℕ) (b : Bx) : b.2 ⊆ (ins i b).2 := by
  induction i with
  | zero => simp [ins_zero]
  | succ i ih =>
    by_cases h : i + 1 ∈ b.2
    · rw [ins_succ_of_mem h]; exact ih
    · rw [ins_succ_of_notMem h]; exact Finset.subset_insert _ _

theorem mem_ins_self (i : ℕ) (b : Bx) : i + 1 ∈ (ins (i + 1) b).2 := by
  by_cases h : i + 1 ∈ b.2
  · rw [ins_succ_of_mem h]; exact subset_ins i b h
  · rw [ins_succ_of_notMem h]; exact Finset.mem_insert_self _ _

/-- `x_{i+2}² = x_{i+1} x_{i+2}` at the level of basis indices. -/
theorem ins_ins_succ (i : ℕ) (b : Bx) : ins (i + 1) (ins (i + 1) b) = ins i (ins (i + 1) b) :=
  ins_succ_of_mem (mem_ins_self i b)

theorem ins_zero_comm (j : ℕ) (b : Bx) : ins 0 (ins j b) = ins j (ins 0 b) := by
  obtain ⟨e, F⟩ := b
  rw [ins_zero, ins_zero, ins_shift]

theorem ins_comm (i j : ℕ) (b : Bx) : ins i (ins j b) = ins j (ins i b) := by
  induction i generalizing j b with
  | zero => exact ins_zero_comm j b
  | succ i ih =>
    induction j generalizing b with
    | zero => exact (ins_zero_comm (i + 1) b).symm
    | succ j ihj =>
      by_cases hi : i + 1 ∈ b.2 <;> by_cases hj : j + 1 ∈ b.2
      · rw [ins_succ_of_mem hj, ins_succ_of_mem (subset_ins j b hi), ins_succ_of_mem hi,
          ins_succ_of_mem (subset_ins i b hj), ih j b]
      · rw [ins_succ_of_mem hi, ins_succ_of_mem (subset_ins (j + 1) b hi), ih (j + 1) b]
      · rw [ins_succ_of_mem hj, ins_succ_of_mem (subset_ins (i + 1) b hj), ihj b]
      · by_cases hij : i = j
        · rw [hij]
        · have hj' : j + 1 ∉ (insert (i + 1) b.2) := by
            simp only [Finset.mem_insert, not_or]; exact ⟨by omega, hj⟩
          have hi' : i + 1 ∉ (insert (j + 1) b.2) := by
            simp only [Finset.mem_insert, not_or]; exact ⟨by omega, hi⟩
          rw [ins_succ_of_notMem hj, ins_succ_of_notMem hi, ins_succ_of_notMem (b := (_, _)) hj',
            ins_succ_of_notMem (b := (_, _)) hi', Finset.insert_comm]

/-- `ins`, indexed by the `ℕ+` variables of `R_214`. -/
def insP (n : ℕ+) (b : Bx) : Bx := ins n.natPred b

instance : LeftCommutative insP := ⟨fun _ _ _ => ins_comm _ _ _⟩

/-- The normal form of the monomial `X^a`. -/
def NF (a : ℕ+ →₀ ℕ) : Bx := Multiset.foldr insP (0, ∅) (Finsupp.toMultiset a)

theorem NF_zero : NF 0 = (0, ∅) := by simp [NF]

theorem NF_single_add (n : ℕ+) (a : ℕ+ →₀ ℕ) :
    NF (Finsupp.single n 1 + a) = ins n.natPred (NF a) := by
  simp only [NF, map_add, Finsupp.toMultiset_single, one_nsmul, Multiset.singleton_add,
    Multiset.foldr_cons]
  rfl

/-! ### The coordinate map `Φ` -/

variable (prm : R_214.Param.{u})

/-- `Φ : K[X] → K^(Bx)`, `X^a ↦ single (NF a) 1`. -/
noncomputable def Φ : R_214Poly prm →ₗ[prm.K] (Bx →₀ prm.K) :=
  (basisMonomials ℕ+ prm.K).constr prm.K fun a => Finsupp.single (NF a) 1

theorem Φ_monomial (a : ℕ+ →₀ ℕ) (c : prm.K) :
    Φ prm (monomial a c) = Finsupp.single (NF a) c := by
  have h : (monomial a c : R_214Poly prm) = c • basisMonomials ℕ+ prm.K a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, Φ, Module.Basis.constr_basis, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem Φ_one : Φ prm 1 = Finsupp.single (0, ∅) 1 := by
  rw [← C_1, ← monomial_zero', Φ_monomial, NF_zero]

theorem Φ_C (c : prm.K) : Φ prm (C c) = Finsupp.single (0, ∅) c := by
  rw [← monomial_zero', Φ_monomial, NF_zero]

/-- Multiplication by `x_{i+1}` on coordinates. -/
noncomputable def T (i : ℕ) : (Bx →₀ prm.K) →ₗ[prm.K] (Bx →₀ prm.K) :=
  Finsupp.lmapDomain prm.K prm.K (ins i)

theorem T_apply (i : ℕ) (v : Bx →₀ prm.K) : T prm i v = Finsupp.mapDomain (ins i) v := rfl

theorem T_single (i : ℕ) (b : Bx) (c : prm.K) :
    T prm i (Finsupp.single b c) = Finsupp.single (ins i b) c := by
  rw [T_apply, Finsupp.mapDomain_single]

theorem T_comm (i j : ℕ) (v : Bx →₀ prm.K) : T prm i (T prm j v) = T prm j (T prm i v) := by
  simp only [T_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext b
  exact ins_comm i j b

theorem T_T_succ (i : ℕ) (v : Bx →₀ prm.K) :
    T prm (i + 1) (T prm (i + 1) v) = T prm i (T prm (i + 1) v) := by
  simp only [T_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext b
  exact ins_ins_succ i b

theorem Φ_X_mul (n : ℕ+) (F : R_214Poly prm) : Φ prm (X n * F) = T prm n.natPred (Φ prm F) := by
  have : (Φ prm).comp (LinearMap.mulLeft prm.K (X n)) = (T prm n.natPred).comp (Φ prm) := by
    refine (basisMonomials ℕ+ prm.K).ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_basisMonomials]
    rw [X, monomial_mul_monomial, one_mul, Φ_monomial, Φ_monomial, NF_single_add, T_single]
  exact LinearMap.congr_fun this F

/-- The ideal of polynomials all of whose multiples are killed by `Φ`. -/
noncomputable def kerΦ : Ideal (R_214Poly prm) where
  carrier := {f | ∀ r, Φ prm (r * f) = 0}
  add_mem' {f g} hf hg r := by rw [mul_add, map_add, hf, hg, add_zero]
  zero_mem' r := by rw [mul_zero, map_zero]
  smul_mem' c {f} hf r := by rw [smul_eq_mul, ← mul_assoc]; exact hf _

theorem I_214_le_kerΦ : I_214 prm ≤ kerΦ prm := by
  rw [I_214, Ideal.span_le]
  rintro _ ⟨n, rfl⟩ r
  have h : r * (X (n + 1) * (X n - X (n + 1)) : R_214Poly prm)
      = X (n + 1) * (X n * r) - X (n + 1) * (X (n + 1) * r) := by ring
  have hn : (n + 1 : ℕ+).natPred = n.natPred + 1 := by
    have := n.pos
    simp [PNat.natPred]
    omega
  rw [h, map_sub, Φ_X_mul, Φ_X_mul, Φ_X_mul, Φ_X_mul, hn, T_T_succ, T_comm, sub_self]

theorem Φ_eq_zero_of_mem {F : R_214Poly prm} (hF : F ∈ I_214 prm) : Φ prm F = 0 := by
  simpa using I_214_le_kerΦ prm hF 1

/-! ### The basis elements in `S` and the map back -/

/-- `xs i = x_{i+1}`. -/
noncomputable def xs (i : ℕ) : R_214Base prm := x_214 prm i.succPNat

theorem xs_natPred (n : ℕ+) : xs prm n.natPred = x_214 prm n := by
  rw [xs, PNat.succPNat_natPred]

theorem xs_rel (i : ℕ) : xs prm (i + 1) * xs prm (i + 1) = xs prm i * xs prm (i + 1) := by
  have hmem : X (i.succPNat + 1) * (X i.succPNat - X (i.succPNat + 1)) ∈ I_214 prm :=
    Ideal.subset_span ⟨i.succPNat, rfl⟩
  have h0 : π_214 prm (X (i.succPNat + 1) * (X i.succPNat - X (i.succPNat + 1))) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := I_214 prm)).mpr hmem
  have he : i.succPNat + 1 = (i + 1).succPNat := PNat.eq (by simp)
  rw [he, map_mul, map_sub] at h0
  have : xs prm (i + 1) * (xs prm i - xs prm (i + 1)) = 0 := h0
  linear_combination -this

/-- The defining relation as `x_{n+1}² = x_n x_{n+1}`. -/
theorem x_sq (n : ℕ+) : x_214 prm (n + 1) * x_214 prm (n + 1) = x_214 prm n * x_214 prm (n + 1) := by
  have h := xs_rel prm n.natPred
  have h1 : (n.natPred + 1).succPNat = n + 1 := PNat.eq (by simp [PNat.natPred]; have := n.pos; omega)
  rwa [xs, xs, h1, PNat.succPNat_natPred] at h

/-- The basis element `x₁ᵉ ∏_{i ∈ F} x_{i+1}`. -/
noncomputable def mono (b : Bx) : R_214Base prm := xs prm 0 ^ b.1 * ∏ i ∈ b.2, xs prm i

theorem mono_zero : mono prm (0, ∅) = 1 := by simp [mono]

theorem mono_mul_xs (i : ℕ) (b : Bx) : mono prm b * xs prm i = mono prm (ins i b) := by
  induction i generalizing b with
  | zero => rw [ins_zero, mono, mono, pow_succ]; ring
  | succ i ih =>
    by_cases h : i + 1 ∈ b.2
    · rw [ins_succ_of_mem h, ← ih]
      have hp : ∏ j ∈ b.2, xs prm j = xs prm (i + 1) * ∏ j ∈ b.2.erase (i + 1), xs prm j :=
        (Finset.mul_prod_erase _ _ h).symm
      rw [mono, hp]
      linear_combination (xs prm 0 ^ b.1 * ∏ j ∈ b.2.erase (i + 1), xs prm j) * xs_rel prm i
    · rw [ins_succ_of_notMem h, mono, mono, Finset.prod_insert h]
      ring

/-- `Ψ (single b c) = c · mono b`. -/
noncomputable def Ψ (v : Bx →₀ prm.K) : R_214Base prm :=
  v.sum fun b c => π_214 prm (C c) * mono prm b

theorem Ψ_single (b : Bx) (c : prm.K) : Ψ prm (Finsupp.single b c) = π_214 prm (C c) * mono prm b :=
  Finsupp.sum_single_index (by simp)

theorem Ψ_add (v w : Bx →₀ prm.K) : Ψ prm (v + w) = Ψ prm v + Ψ prm w :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

theorem Ψ_zero : Ψ prm 0 = 0 := Finsupp.sum_zero_index

theorem Ψ_T (i : ℕ) (v : Bx →₀ prm.K) : Ψ prm (T prm i v) = Ψ prm v * xs prm i := by
  induction v using Finsupp.induction_linear with
  | zero => simp [Ψ_zero]
  | add v w hv hw => rw [map_add, Ψ_add, Ψ_add, hv, hw, add_mul]
  | single b c => rw [T_single, Ψ_single, Ψ_single, mul_assoc, mono_mul_xs]

theorem π_eq_Ψ_Φ (F : R_214Poly prm) : π_214 prm F = Ψ prm (Φ prm F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [Φ_C, Ψ_single, mono_zero, mul_one]
  | add F G hF hG => rw [map_add, map_add, Ψ_add, hF, hG]
  | mul_X F n hF =>
    rw [map_mul, mul_comm F, Φ_X_mul, Ψ_T, ← hF, xs_natPred]
    rfl

/-- **The coordinate criterion**: `π F = 0 ↔ Φ F = 0`. -/
theorem π_eq_zero_iff (F : R_214Poly prm) : π_214 prm F = 0 ↔ Φ prm F = 0 := by
  constructor
  · intro h
    exact Φ_eq_zero_of_mem prm ((Ideal.Quotient.eq_zero_iff_mem (I := I_214 prm)).mp h)
  · intro h
    rw [π_eq_Ψ_Φ, h, Ψ_zero]

/-- A polynomial representative of the basis element `mono b`. -/
noncomputable def monoPoly (b : Bx) : R_214Poly prm :=
  X 1 ^ b.1 * ∏ i ∈ b.2, X i.succPNat

theorem π_monoPoly (b : Bx) : π_214 prm (monoPoly prm b) = mono prm b := by
  simp [monoPoly, mono, map_prod, xs, x_214]
  rfl

theorem Φ_monoPoly (b : Bx) (hb : 0 ∉ b.2) : Φ prm (monoPoly prm b) = Finsupp.single b 1 := by
  obtain ⟨e, F⟩ := b
  simp only at hb
  induction F using Finset.induction_on with
  | empty =>
    induction e with
    | zero => simp [monoPoly, Φ_one]
    | succ e ih =>
      have h1 : monoPoly prm (e + 1, ∅) = X 1 * monoPoly prm (e, ∅) := by
        simp [monoPoly, pow_succ, mul_comm]
      rw [h1, Φ_X_mul, ih, T_single]
      rfl
  | insert i F hi ih =>
    have hi0 : i ≠ 0 := fun h => hb (h ▸ Finset.mem_insert_self _ _)
    have h1 : monoPoly prm (e, insert i F) = X i.succPNat * monoPoly prm (e, F) := by
      simp only [monoPoly, Finset.prod_insert hi]
      ring
    rw [h1, Φ_X_mul, ih (fun h => hb (Finset.mem_insert_of_mem h)), T_single, Nat.natPred_succPNat]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [ins_succ_of_notMem (b := (e, F)) hi]

/-- Distinct basis elements are distinct in `S`. -/
theorem mono_sub_mono_ne_zero {b c : Bx} (hbc : b ≠ c) (hb : 0 ∉ b.2) (hc : 0 ∉ c.2) :
    mono prm b - mono prm c ≠ 0 := by
  rw [← π_monoPoly, ← π_monoPoly, ← map_sub, Ne, π_eq_zero_iff, map_sub, Φ_monoPoly prm b hb,
    Φ_monoPoly prm c hc]
  intro h
  have := congrArg (fun v => v b) h
  simp [Finsupp.single_eq_of_ne hbc] at this

theorem mono_ne_zero {b : Bx} (hb : 0 ∉ b.2) : mono prm b ≠ 0 := by
  rw [← π_monoPoly, Ne, π_eq_zero_iff, Φ_monoPoly prm b hb]
  simp

/-- Multiplying `x₂ ⋯ x_{m+1}` by any `x_{k+1}`, `k ≤ m`, parks the new factor at `x₁`. -/
theorem ins_Icc {k m : ℕ} (hk : k ≤ m) (e : ℕ) :
    ins k (e, Finset.Icc 1 m) = (e + 1, Finset.Icc 1 m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ins_succ_of_mem (b := (e, _)) (by simp; omega), ih (by omega)]

theorem ins_zero_injective : Function.Injective (ins 0) := by
  intro b c h
  simp only [ins_zero, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

/-- **`x₁` is a nonzerodivisor of `S`** (Heinzer–Lantz). -/
theorem mul_x_one_eq_zero {f : R_214Base prm} (h : f * x_214 prm 1 = 0) : f = 0 := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm f
  have h1 : π_214 prm (X 1 * F) = 0 := by rw [map_mul, mul_comm]; exact h
  rw [π_eq_zero_iff] at h1 ⊢
  rw [Φ_X_mul, T_apply] at h1
  have h2 : (1 : ℕ+).natPred = 0 := rfl
  rw [h2] at h1
  exact Finsupp.mapDomain_injective ins_zero_injective (h1.trans Finsupp.mapDomain_zero.symm)

/-- **`x₁` is a nonzerodivisor of `R_214`.** -/
theorem mul_x_one_eq_zero_loc {y : R_214 prm}
    (h : y * algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 1) = 0) : y = 0 := by
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl y
  have hspec := IsLocalization.mk'_spec (R_214 prm) f s
  have hf : f * x_214 prm 1 = 0 := by
    apply algebraMap_injective prm
    rw [map_mul, map_zero, ← hspec]
    linear_combination (algebraMap (R_214Base prm) (R_214 prm) (s : R_214Base prm)) * h
  change IsLocalization.mk' (R_214 prm) f s = 0
  rw [mul_x_one_eq_zero prm hf, IsLocalization.mk'_zero]

theorem x_one_mem_maximalIdeal :
    algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 1) ∈ IsLocalRing.maximalIdeal (R_214 prm) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (R_214 prm) (m_214 prm) _).mpr
    (Ideal.subset_span ⟨1, rfl⟩)

end R_214

end DartLean
