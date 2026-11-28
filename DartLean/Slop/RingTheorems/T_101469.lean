module

public import DartLean.Slop.Excellence.J2ChainObstruction
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_97.Def
import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

namespace DartLean

/-! # The nilradical of a J-2 ring is T-nilpotent -/

private def partialProducts {R : Type*} [Mul R] (f : ℕ → R) : ℕ → R
  | 0 => f 0
  | n + 1 => partialProducts f n * f (n + 1)

/-- Localizing a maximal-disjoint quotient at the union of the annihilators of
the partial products gives a chain that violates the J-2 chain obstruction. -/
theorem IsJ2.exists_prod_eq_zero_of_isNilpotent {R : Type*} [CommRing R]
    (hJ : IsJ2 R) (f : ℕ → R) (hf : ∀ n, IsNilpotent (f n)) :
    ∃ n, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0 := by
  classical
  have hprod (n : ℕ) : (List.ofFn (fun i : Fin (n + 1) => f i)).prod =
      partialProducts f n := by
    induction n with
    | zero => simp [partialProducts, List.ofFn_succ]
    | succ n ih =>
      rw [List.ofFn_succ', List.prod_concat, partialProducts]
      exact congrArg (· * f (n + 1)) (by simpa only [Fin.val_castSucc] using ih)
  by_contra! hn
  let p := partialProducts f
  have hp (n : ℕ) : p n ≠ 0 := by simpa only [hprod, p] using hn n
  let good : Set (Ideal R) := {I | ∀ n, p n ∉ I}
  have hbot : (⊥ : Ideal R) ∈ good := fun n h => hp n ((Submodule.mem_bot R).mp h)
  obtain ⟨I, _, hI⟩ := zorn_le_nonempty₀ good (fun c hc hchain x hx => by
    have : Nonempty c := ⟨⟨x, hx⟩⟩
    refine ⟨sSup c, ?_, fun _ => le_sSup⟩
    intro n hn'
    obtain ⟨K, hK⟩ := (Submodule.mem_iSup_of_directed _ hchain.directed).mp
      (sSup_eq_iSup' c ▸ hn')
    exact hc K.property n hK) ⊥ hbot
  let S := R ⧸ I
  let q : R →+* S := Ideal.Quotient.mk I
  let a : ℕ → S := fun n => q (p n)
  have ha (n : ℕ) : a n ≠ 0 := fun hz => hI.1 n (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hsucc (n : ℕ) : a (n + 1) = a n * q (f (n + 1)) := map_mul q _ _
  have hdetect (x : S) (hx : x ≠ 0) : ∃ n t, t * x = a n := by
    let K := Ideal.span {x}
    have hlt : I < Ideal.comap q K := by
      refine lt_of_le_of_ne (fun r hr => ?_) ?_
      · change q r ∈ K
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
        exact K.zero_mem
      · intro he
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        apply hx
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [he]
        exact Ideal.mem_span_singleton_self _
    have hbad := hI.not_prop_of_gt hlt
    change ¬ ∀ n, p n ∉ Ideal.comap q K at hbad
    push Not at hbad
    obtain ⟨n, hn⟩ := hbad
    exact ⟨n, Ideal.mem_span_singleton'.mp (show a n ∈ K from hn)⟩
  let J : ℕ → Ideal S := fun n =>
    { carrier := {x | x * a n = 0}
      zero_mem' := zero_mul _
      add_mem' := fun {x y} hx hy => by
        change x * a n = 0 at hx
        change y * a n = 0 at hy
        change (x + y) * a n = 0
        rw [add_mul, hx, hy, add_zero]
      smul_mem' := fun t x hx => by
        change t * x * a n = 0
        rw [mul_assoc, hx, mul_zero] }
  have hmem (n : ℕ) (x : S) : x ∈ J n ↔ x * a n = 0 := Iff.rfl
  have hmono : Monotone J := monotone_nat_of_le_succ fun n x hx => by
    rw [hmem, hsucc, ← mul_assoc, (hmem n x).mp hx, zero_mul]
  let P := ⨆ n, J n
  have hP (x : S) : x ∈ P ↔ ∃ n, x ∈ J n :=
    Submodule.mem_iSup_of_directed _ hmono.directed_le
  have hprime : P.IsPrime := by
    refine ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
    · obtain ⟨n, hn⟩ := (hP 1).mp (ht ▸ Submodule.mem_top)
      exact ha n (by simpa using (hmem n 1).mp hn)
    · by_cases hy : y ∈ P
      · exact Or.inr hy
      obtain ⟨n, hn⟩ := (hP (x * y)).mp hxy
      obtain ⟨m, t, ht⟩ := hdetect (y * a n)
        (fun hz => hy ((hP y).mpr ⟨n, (hmem n y).mpr hz⟩))
      refine Or.inl ((hP x).mpr ⟨m, (hmem m x).mpr ?_⟩)
      rw [← ht, mul_left_comm, ← mul_assoc x, (hmem n _).mp hn, mul_zero]
  let L := Localization.AtPrime P
  let l := algebraMap S L
  let m := IsLocalRing.maximalIdeal L
  have hm : P.map l = m := IsLocalization.AtPrime.map_eq_maximalIdeal P L
  let K := fun n => (J n).map l
  have hKmono : Monotone K := fun _ _ h => Ideal.map_mono (hmono h)
  have hKm (n : ℕ) : K n ≤ m := hm ▸ Ideal.map_mono (le_iSup J n)
  have hcov (x : L) (hx : x ∈ m) : ∃ n, x ∈ K n := by
    have hEq : (⨆ n, K n) = m := by
      rw [← hm, Ideal.map_iSup]
    exact (Submodule.mem_iSup_of_directed _ hKmono.directed_le).mp (hEq ▸ hx)
  have hsurvive (n : ℕ) : l (a n) ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl L (a n)).mp hz
    exact t.property ((hP t).mpr ⟨n, (hmem n t).mpr ht⟩)
  have hne (n : ℕ) : K n ≠ m := by
    intro heq
    have hnil : IsNilpotent (q (f (n + 1))) := (hf _).map q
    obtain ⟨k, hk⟩ := hnil
    have hq : q (f (n + 1)) ∈ P := hprime.mem_of_pow_mem k (hk ▸ P.zero_mem)
    have hqK : l (q (f (n + 1))) ∈ K n := by
      rw [heq, ← hm]
      exact Ideal.mem_map_of_mem l hq
    have hkill : K n ≤ (Submodule.span L {l (a n)}).annihilator := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change l x ∈ (Submodule.span L {l (a n)}).annihilator
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, ← map_mul,
        (hmem n x).mp hx, map_zero]
    apply hsurvive (n + 1)
    rw [hsucc, map_mul, mul_comm]
    exact (Submodule.mem_annihilator_span_singleton _ _).mp (hkill hqK)
  have hJL : IsJ2 L := (hJ.of_finiteType (A := S) inferInstance).of_isLocalization P.primeCompl L
  let : Field (L ⧸ m) := Ideal.Quotient.field m
  exact NotJ2.not_isJ2_of_chain_ne m K hKmono hKm hcov hne hJL

/-- A nil Jacobson radical in a J-2 ring is contained in its T-nilpotent nilradical. -/
@[dart_ring_theorem]
theorem T_101469 {R : Type*} [Ring R] :
    P_134 R ∧ P_22 R → P_97.left R := by
  rintro ⟨⟨hcomm, hJ⟩, hnil⟩ f hf
  have : IsMulCommutative R := hcomm
  let : CommRing R := IsMulCommutative.instCommRing
  exact IsJ2.exists_prod_eq_zero_of_isNilpotent hJ f (fun n => hnil _ (hf n))

end DartLean
