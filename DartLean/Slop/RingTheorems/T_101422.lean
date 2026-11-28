module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.RingProperties.P_156.Def
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

/-! # Semicommutative rings of finite uniform dimension are McCoy

Use the semisimple quotient of the endomorphism ring of the injective hull of the
regular module. On its regular module, the coefficient action inherits the property
that a zero product permits insertion of a ring element. A finite-length argument
makes polynomial multiplication injective whenever the coefficients have no common
nonzero annihilator. A linear left inverse over the semisimple quotient then lifts
to a left inverse modulo maps with essential kernel. -/

universe u v w

namespace DartLean

namespace FiniteUniformMcCoy

open MulOpposite

section Insertion

variable {B : Type u} [Monoid B] {S : Type v} [Ring S]
variable {M : Type w} [AddCommGroup M] [Module S M]

/-- Right operators admit insertion between a vector and any operator that kills it. -/
private def Insertion (ρ : B →* (Module.End S M)ᵐᵒᵖ) : Prop :=
  ∀ (x : M) (a b : B), unop (ρ a) x = 0 → unop (ρ a) (unop (ρ b) x) = 0

private theorem act_mul (ρ : B →* (Module.End S M)ᵐᵒᵖ) (a b : B) (x : M) :
    unop (ρ (a * b)) x = unop (ρ b) (unop (ρ a) x) := by
  rw [map_mul, unop_mul, mul_apply_eq_comp]

private def kernelIntersection (ρ : B →* (Module.End S M)ᵐᵒᵖ) (L : Finset B) :
    Submodule S M :=
  L.inf (fun b => LinearMap.ker (unop (ρ b)))

private theorem mem_kernelIntersection (ρ : B →* (Module.End S M)ᵐᵒᵖ) {L : Finset B}
    {x : M} : x ∈ kernelIntersection ρ L ↔ ∀ b ∈ L, unop (ρ b) x = 0 := by
  change x ∈ L.inf _ ↔ _
  induction L using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.inf_cons, Submodule.mem_inf, LinearMap.mem_ker, ih, Finset.mem_cons]
    exact ⟨fun h b hb => hb.elim (fun e => e ▸ h.1) (h.2 b),
      fun h => ⟨h a (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩⟩

private theorem kernelIntersection_stable (ρ : B →* (Module.End S M)ᵐᵒᵖ)
    (hρ : Insertion ρ) {L : Finset B} {x : M} (hx : x ∈ kernelIntersection ρ L) (b : B) :
    unop (ρ b) x ∈ kernelIntersection ρ L :=
  (mem_kernelIntersection ρ).2 fun a ha => hρ x a b ((mem_kernelIntersection ρ).1 hx a ha)

private def restrictAction (ρ : B →* (Module.End S M)ᵐᵒᵖ) (K : Submodule S M)
    (hK : ∀ b : B, ∀ x ∈ K, unop (ρ b) x ∈ K) :
    B →* (Module.End S K)ᵐᵒᵖ where
  toFun b := op ((unop (ρ b)).restrict (hK b))
  map_one' := by
    apply unop_injective
    ext x
    change (unop (ρ 1)) (x : M) = x
    rw [map_one, unop_one, one_apply_eq_self]
  map_mul' a b := by
    apply unop_injective
    ext x
    change unop (ρ (a * b)) (x : M) = unop (ρ b) (unop (ρ a) (x : M))
    exact act_mul ρ _ _ _

private def quotientAction (ρ : B →* (Module.End S M)ᵐᵒᵖ) (K : Submodule S M)
    (hK : ∀ b : B, ∀ x ∈ K, unop (ρ b) x ∈ K) :
    B →* (Module.End S (M ⧸ K))ᵐᵒᵖ where
  toFun b := op (K.mapQ K (unop (ρ b)) (hK b))
  map_one' := by
    apply unop_injective
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    change K.mkQ (unop (ρ 1) x) = K.mkQ x
    rw [map_one, unop_one, one_apply_eq_self]
  map_mul' a b := by
    apply unop_injective
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    change K.mkQ (unop (ρ (a * b)) x) = K.mkQ (unop (ρ b) (unop (ρ a) x))
    rw [act_mul]

private theorem insertion_restrictAction (ρ : B →* (Module.End S M)ᵐᵒᵖ)
    (hρ : Insertion ρ) (K : Submodule S M) (hK : ∀ b : B, ∀ x ∈ K, unop (ρ b) x ∈ K) :
    Insertion (restrictAction ρ K hK) := by
  intro x a b hx
  apply Subtype.ext
  exact hρ x a b (congrArg Subtype.val hx)

private theorem insertion_quotientAction (ρ : B →* (Module.End S M)ᵐᵒᵖ)
    (hρ : Insertion ρ) (L : Finset B) :
    Insertion (quotientAction ρ (kernelIntersection ρ L)
      (fun b _ hx => kernelIntersection_stable ρ hρ hx b)) := by
  let K := kernelIntersection ρ L
  intro q a b hq
  obtain ⟨x, rfl⟩ := K.mkQ_surjective q
  change K.mkQ (unop (ρ a) x) = 0 at hq
  change K.mkQ (unop (ρ a) (unop (ρ b) x)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq ⊢
  refine (mem_kernelIntersection ρ).2 fun c hc => ?_
  have h := (mem_kernelIntersection ρ).1 hq c hc
  rw [← act_mul] at h ⊢
  exact hρ x (a * c) b h

private theorem ker_nonzero_proper (ρ : B →* (Module.End S M)ᵐᵒᵖ)
    (a : ℕ → B) (v : ℕ → M)
    (hzero : ∀ n, ∑ k ∈ Finset.range (n + 1), unop (ρ (a (n - k))) (v k) = 0)
    (hjoint : ∀ x : M, (∀ j, unop (ρ (a j)) x = 0) → x = 0)
    (hv : ∃ j, v j ≠ 0) :
    ∃ j, LinearMap.ker (unop (ρ (a j))) ≠ ⊥ ∧
      LinearMap.ker (unop (ρ (a j))) ≠ ⊤ := by
  classical
  let i := Nat.find hv
  have hi : v i ≠ 0 := Nat.find_spec hv
  have hei : ∀ k < i, v k = 0 := fun k hk => by simpa using Nat.find_min hv hk
  have ex : ∃ j, unop (ρ (a j)) ≠ 0 := by
    by_contra! h
    exact hi (hjoint _ fun j => by simp [h j])
  let j := Nat.find ex
  have hj : unop (ρ (a j)) ≠ 0 := Nat.find_spec ex
  have hej : ∀ k < j, unop (ρ (a k)) = 0 := fun k hk => by simpa using Nat.find_min ex hk
  have h := hzero (i + j)
  rw [Finset.sum_eq_single i] at h
  · rw [show i + j - i = j by omega] at h
    exact ⟨j, (Submodule.ne_bot_iff _).mpr ⟨v i, h, hi⟩,
      fun eh => hj (LinearMap.ker_eq_top.mp eh)⟩
  · intro k hk hki
    by_cases hki' : k < i
    · rw [hei _ hki', map_zero]
    · have hk' := Finset.mem_range.mp hk
      rw [hej _ (by omega), LinearMap.zero_apply]
  · simp

/-- In a finite-length module with insertion, polynomial multiplication by operators
with zero joint kernel is injective on coefficient sequences. -/
private theorem sequence_eq_zero (M : Type w) [AddCommGroup M] [Module S M]
    [IsArtinian S M] [IsNoetherian S M] (ρ : B →* (Module.End S M)ᵐᵒᵖ) (hρ : Insertion ρ)
    (a : ℕ → B) (v : ℕ → M)
    (hzero : ∀ n, ∑ k ∈ Finset.range (n + 1), unop (ρ (a (n - k))) (v k) = 0)
    (hjoint : ∀ x : M, (∀ j, unop (ρ (a j)) x = 0) → x = 0) :
    ∀ j, v j = 0 := by
  classical
  by_contra! hv
  obtain ⟨j, hj₀, hj₁⟩ := ker_nonzero_proper ρ a v hzero hjoint hv
  let candidates : Set (Submodule S M) :=
    {K | K ≠ ⊥ ∧ ∃ L : Finset B, K = kernelIntersection ρ L}
  have hcand : LinearMap.ker (unop (ρ (a j))) ∈ candidates :=
    ⟨hj₀, {a j}, by simp [kernelIntersection]⟩
  obtain ⟨K, hmem, hmin⟩ := (wellFounded_lt (α := Submodule S M)).has_min _ ⟨_, hcand⟩
  have hKtop : K ≠ ⊤ := fun h => hmin _ hcand (h ▸ lt_top_iff_ne_top.mpr hj₁)
  obtain ⟨hKbot, L, rfl⟩ := hmem
  let K := kernelIntersection ρ L
  have hK (b : B) (x : M) (hx : x ∈ K) : unop (ρ b) x ∈ K :=
    kernelIntersection_stable ρ hρ hx b
  by_cases hvK : ∀ k, v k ∈ K
  · let ρK := restrictAction ρ K hK
    let vK : ℕ → K := fun k => ⟨v k, hvK k⟩
    have hzeroK : ∀ n, ∑ k ∈ Finset.range (n + 1), unop (ρK (a (n - k))) (vK k) = 0 := by
      intro n
      apply Subtype.ext
      change K.subtype (∑ k ∈ Finset.range (n + 1), unop (ρK (a (n - k))) (vK k)) = 0
      rw [map_sum]
      exact hzero n
    have hjointK : ∀ x : K, (∀ j, unop (ρK (a j)) x = 0) → x = 0 := by
      intro x hx
      apply Subtype.ext
      exact hjoint x fun j => congrArg Subtype.val (hx j)
    have hlt : Module.length S K < Module.length S M := Submodule.length_lt hKtop
    obtain ⟨i, hi⟩ := hv
    apply hi
    exact congrArg (fun x : K => (x : M))
      (sequence_eq_zero K ρK (insertion_restrictAction ρ hρ K hK) a vK hzeroK hjointK i)
  · let ρQ := quotientAction ρ K hK
    let vQ : ℕ → (M ⧸ K) := fun k => K.mkQ (v k)
    have hzeroQ : ∀ n, ∑ k ∈ Finset.range (n + 1), unop (ρQ (a (n - k))) (vQ k) = 0 := by
      intro n
      change ∑ k ∈ Finset.range (n + 1), K.mkQ (unop (ρ (a (n - k))) (v k)) = 0
      rw [← map_sum, hzero, map_zero]
    have hlt : Module.length S (M ⧸ K) < Module.length S M := K.length_quotient_lt hKbot
    have hQ : ∃ q : M ⧸ K, q ≠ 0 ∧ ∀ j, unop (ρQ (a j)) q = 0 := by
      by_contra! hn
      have h := sequence_eq_zero (M ⧸ K) ρQ (insertion_quotientAction ρ hρ L) a vQ hzeroQ
        (fun q hq => by by_contra hq'; obtain ⟨j, hj⟩ := hn q hq'; exact hj (hq j))
      apply hvK
      intro k
      exact (Submodule.Quotient.mk_eq_zero K).mp (h k)
    obtain ⟨q, hq, hqker⟩ := hQ
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    have hxK : x ∉ K := fun hx => hq ((Submodule.Quotient.mk_eq_zero K).mpr hx)
    have hx (j : ℕ) : unop (ρ (a j)) x ∈ K :=
      (Submodule.Quotient.mk_eq_zero K).mp (hqker j)
    -- Some coefficient acts nontrivially on K, and minimality makes it invertible there.
    obtain ⟨y, hyK, hy⟩ := (Submodule.ne_bot_iff K).mp hKbot
    have hcoef : ∃ j, unop (ρ (a j)) y ≠ 0 := by
      by_contra! h
      exact hy (hjoint y h)
    obtain ⟨j, hj⟩ := hcoef
    let A := unop (ρ (a j))
    have hmeet : K ⊓ LinearMap.ker A = ⊥ := by
      by_contra hp
      have heq : K ⊓ LinearMap.ker A = kernelIntersection ρ (insert (a j) L) := by
        ext z
        change z ∈ kernelIntersection ρ L ⊓ LinearMap.ker A ↔ _
        simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_kernelIntersection, Finset.mem_insert, A]
        exact ⟨fun h b hb => hb.elim (fun e => e ▸ h.2) (h.1 b),
          fun h => ⟨fun b hb => h b (Or.inr hb), h _ (Or.inl rfl)⟩⟩
      refine hmin _ ⟨hp, insert (a j) L, heq⟩ (lt_of_le_of_ne inf_le_left ?_)
      intro he
      exact hj ((he ▸ hyK : y ∈ K ⊓ LinearMap.ker A).2)
    let AK : Module.End S K := A.restrict (hK (a j))
    have hAK : Function.Injective AK := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      have hmem : (z : M) ∈ K ⊓ LinearMap.ker A := ⟨z.property, congrArg Subtype.val hz⟩
      rw [hmeet] at hmem
      exact Subtype.ext hmem
    have hsurj : Function.Surjective AK := IsArtinian.surjective_of_injective_endomorphism AK hAK
    obtain ⟨z, hz⟩ := hsurj ⟨A x, hx j⟩
    let t := x - (z : M)
    have ht : t ∉ K := fun h => hxK (by simpa [t] using K.add_mem h z.property)
    have hAt : A t = 0 := by
      simp only [t, map_sub]
      exact sub_eq_zero.mpr (congrArg (fun z : K => (z : M)) hz).symm
    have hav (k : ℕ) : unop (ρ (a k)) t ∈ K := by
      rw [show t = x - (z : M) from rfl, map_sub]
      exact K.sub_mem (hx k) (hK _ _ z.property)
    apply ht
    rw [hjoint t (fun k => by
      have hA : A (unop (ρ (a k)) t) = 0 := hρ t (a j) (a k) hAt
      have hh : unop (ρ (a k)) t ∈ K ⊓ LinearMap.ker A := ⟨hav k, hA⟩
      rwa [hmeet, Submodule.mem_bot] at hh)]
    exact K.zero_mem
termination_by (Module.length S M).toNat
decreasing_by
  all_goals
    apply ENat.natCast_lt_natCast.mp
    rw [ENat.natCast_toNat Module.length_ne_top, ENat.natCast_toNat Module.length_ne_top]
    exact hlt

end Insertion

section Matrices

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]
variable {ι κ μ : Type*} [Fintype ι]

/-- A matrix of opposite endomorphisms acts on row vectors over E. -/
private noncomputable def matrixAction (A : Matrix ι κ (Module.End R E)ᵐᵒᵖ) :
    (ι → E) →ₗ[R] (κ → E) :=
  LinearMap.pi fun j => ∑ i, unop (A i j) ∘ₗ LinearMap.proj i

private theorem matrixAction_apply (A : Matrix ι κ (Module.End R E)ᵐᵒᵖ)
    (v : ι → E) (j : κ) : matrixAction A v j = ∑ i, unop (A i j) (v i) := by
  simp [matrixAction, LinearMap.sum_apply]

private theorem matrixAction_mul [Fintype κ] (A : Matrix ι κ (Module.End R E)ᵐᵒᵖ)
    (B : Matrix κ μ (Module.End R E)ᵐᵒᵖ) (v : ι → E) :
    matrixAction (A * B) v = matrixAction B (matrixAction A v) := by
  ext j
  simp only [matrixAction_apply, Matrix.mul_apply, Finset.unop_sum, unop_mul, LinearMap.sum_apply,
    mul_apply_eq_comp, map_sum]
  exact Finset.sum_comm

private abbrev QuotientEnd (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E] :=
  Module.End R E ⧸ QCNonIBN.singularIdeal R E

private def residue : (Module.End R E)ᵐᵒᵖ →+* (QuotientEnd R E)ᵐᵒᵖ :=
  (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)).op

/-- A matrix with a left inverse on the quotient is injective on the original module.
The product of the lifted matrices differs from the identity by maps with essential
kernel in every entry. -/
private theorem matrixAction_injective [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ (Module.End R E)ᵐᵒᵖ)
    (B : Matrix κ ι (QuotientEnd R E)ᵐᵒᵖ)
    (hAB : A.map (residue (R := R) (E := E)) * B = 1) :
    Function.Injective (matrixAction A) := by
  classical
  have hex : ∀ j i, ∃ b : (Module.End R E)ᵐᵒᵖ, residue b = B j i := by
    intro j i
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (unop (B j i))
    exact ⟨op b, (congrArg op hb).trans (op_unop _)⟩
  choose b hb using hex
  let P : Matrix κ ι (Module.End R E)ᵐᵒᵖ := b
  have hP : P.map (residue (R := R) (E := E)) = B := by ext j i; exact hb j i
  have hprod : (A * P).map (residue (R := R) (E := E)) = 1 := by
    rw [Matrix.map_mul, hP, hAB]
  let D : Matrix ι ι (Module.End R E)ᵐᵒᵖ := A * P - 1
  have hD (i j : ι) : IsEssential (LinearMap.ker (unop (D i j))) := by
    apply QCNonIBN.mem_singularIdeal.mp
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply op_injective
    change residue (D i j) = 0
    have hDmap : D.map (residue (R := R) (E := E)) = 0 := by
      rw [show D = A * P - 1 from rfl, Matrix.map_sub _ (map_sub _), hprod,
        Matrix.map_one _ (map_zero _) (map_one _), sub_self]
    exact congrFun (congrFun hDmap i) j
  let F : ι × ι → Submodule R (ι → E) := fun p =>
    (LinearMap.ker (unop (D p.1 p.2))).comap (LinearMap.proj p.1)
  let W := (Finset.univ : Finset (ι × ι)).inf F
  have hW : IsEssential W :=
    FPFDeltaStar.isEssential_finset_inf _ _ fun p _ => essential_comap _ (hD p.1 p.2)
  rw [← LinearMap.ker_eq_bot]
  by_contra hker
  obtain ⟨v, ⟨hv, hvker⟩, hv0⟩ := (Submodule.ne_bot_iff _).mp (hW _ hker)
  have hvA : matrixAction A v = 0 := hvker
  have hvAP : matrixAction (A * P) v = 0 := by rw [matrixAction_mul, hvA, map_zero]
  have hentry (i j : ι) : unop ((A * P) i j) (v i) = unop ((1 : Matrix ι ι (Module.End R E)ᵐᵒᵖ) i j) (v i) := by
    have hmem : v ∈ F (i, j) := (Finset.inf_le (Finset.mem_univ (i, j)) : W ≤ _ ) hv
    have hentry₀ : unop (D i j) (v i) = 0 := hmem
    simpa only [D, Matrix.sub_apply, unop_sub, LinearMap.sub_apply, sub_eq_zero] using hentry₀
  apply hv0
  ext j
  have h := congrFun hvAP j
  simpa [matrixAction_apply, hentry, Matrix.one_apply, apply_ite, ite_apply] using h

end Matrices

section RegularModule

variable {Q : Type w} [Ring Q] {R : Type u} [Ring R]

private def rightMultiplication (φ : R →+* Q) : R →* (Module.End Q Q)ᵐᵒᵖ where
  toFun r := op (LinearMap.mulRight Q (φ r))
  map_one' := by
    apply unop_injective
    apply LinearMap.ext
    intro x
    simp
  map_mul' r s := by
    apply unop_injective
    apply LinearMap.ext
    intro x
    simp [mul_assoc, mul_apply_eq_comp]

private theorem matrix_vecMul_injective [IsSemisimpleRing Q] (φ : R →+* Q)
    (hφ : Insertion (rightMultiplication φ)) (g : Polynomial R)
    (hann : ∀ x : Q, (∀ j, x * φ (g.coeff j) = 0) → x = 0) (n : ℕ) :
    Function.Injective ((Matrix.of (fun (i : Fin n) (j : Fin (n + g.natDegree)) =>
      if (i : ℕ) ≤ j then φ (g.coeff (j - i)) else 0)).vecMulLinear) := by
  classical
  let m := n + g.natDegree
  let C : Matrix (Fin n) (Fin m) Q :=
    Matrix.of fun i j => if (i : ℕ) ≤ j then φ (g.coeff (j - i)) else 0
  change Function.Injective C.vecMulLinear
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hxC : C.vecMulLinear x = 0 := hx
  let v : ℕ → Q := fun i => if h : i < n then x ⟨i, h⟩ else 0
  have hv (j : ℕ) : ∑ i ∈ Finset.range (j + 1), v i * φ (g.coeff (j - i)) = 0 := by
    by_cases hj : j < m
    · have h := congrFun hxC ⟨j, hj⟩
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, C, Matrix.of_apply,
        Pi.zero_apply] at h
      rw [← h, Finset.sum_fin_eq_sum_range]
      let t : ℕ → Q := fun i => if i ≤ j then v i * φ (g.coeff (j - i)) else 0
      have ht (i : ℕ) (hi : i < n) :
          t i = x ⟨i, hi⟩ * (if i ≤ j then φ (g.coeff (j - i)) else 0) := by
        by_cases hle : i ≤ j <;> simp [t, v, hi, hle]
      have h₁ : ∑ i ∈ Finset.range (j + 1), v i * φ (g.coeff (j - i)) =
          ∑ i ∈ Finset.range (max n (j + 1)), t i := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_right n (j + 1))) (f := t)
          (fun i _ hi => by simp [t, show ¬ i ≤ j by simpa using hi])]
        exact Finset.sum_congr rfl fun i hi => by
          have hle : i ≤ j := by have := Finset.mem_range.mp hi; omega
          simp [t, hle]
      have h₂ : ∑ i ∈ Finset.range n, t i = ∑ i ∈ Finset.range (max n (j + 1)), t i :=
        Finset.sum_subset (Finset.range_mono (le_max_left n (j + 1))) fun i _ hi => by
          have hin : ¬ i < n := by simpa using hi
          simp [t, v, hin]
      rw [h₁, ← h₂]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin := Finset.mem_range.mp hi
      simpa only [dite_eq_left hin] using ht i hin
    · apply Finset.sum_eq_zero
      intro i hi
      by_cases hin : i < n
      · have hdeg : g.natDegree < j - i := by dsimp [m] at hj; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, map_zero, mul_zero]
      · simp [v, hin]
  have hz := sequence_eq_zero Q (rightMultiplication φ) hφ g.coeff v hv hann
  rw [Submodule.mem_bot]
  ext j
  have h := hz j
  change x j = 0
  simpa [v, j.isLt] using h

end RegularModule

section Hull

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]
variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

open HullSemisimpleRep in
private theorem essential_ext_mul {H : Module.End R E} {a : R}
    (h : residue (op H) * rep hι a = 0) :
    IsEssential (LinearMap.ker (ext hι a * H)) := by
  apply QCNonIBN.mem_singularIdeal.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply op_injective
  change residue (op (ext hι a * H)) = 0
  rwa [op_mul, map_mul]

open HullSemisimpleRep in
private theorem insertion_rep (hsemi : P_32 R) :
    Insertion (rightMultiplication (rep hι)) := by
  intro x a b hxa
  change x * rep hι a = 0 at hxa
  change x * rep hι b * rep hι a = 0
  obtain ⟨H, hH⟩ := Ideal.Quotient.mk_surjective (unop x)
  have hx : residue (op H) = x := (congrArg op hH).trans (op_unop x)
  rw [← hx] at hxa ⊢
  have hass := essential_ext_mul hι hxa
  have hs : IsEssential (LinearMap.ker (ext hι a * ext hι b * H)) := by
    refine (essential_inf hass (essential_comap H hι.essential_range)).mono ?_
    intro y hy
    obtain ⟨z, hz⟩ := hy.2
    have hy₀ : ext hι a (H y) = 0 := hy.1
    have hza : z * a = 0 := hι.injective_map (by rw [← ext_apply hι a, hz, hy₀, map_zero])
    change ext hι a (ext hι b (H y)) = 0
    rw [← hz, ext_apply, ext_apply, hsemi z a hza b, map_zero]
  change residue (op H) * residue (op (ext hι b)) * residue (op (ext hι a)) = 0
  rw [← map_mul, ← map_mul, ← op_mul, ← op_mul, ← mul_assoc]
  exact congrArg op (Ideal.Quotient.eq_zero_iff_mem.mpr (QCNonIBN.mem_singularIdeal.mpr hs))

open HullSemisimpleRep in
private theorem commonKernel_rep (g : Polynomial R)
    (hno : ∀ r : R, (∀ j, r * g.coeff j = 0) → r = 0) :
    ∀ x : (QuotientEnd R E)ᵐᵒᵖ, (∀ j, x * rep hι (g.coeff j) = 0) → x = 0 := by
  intro x hx
  obtain ⟨H, hH⟩ := Ideal.Quotient.mk_surjective (unop x)
  have hHx : residue (op H) = x := (congrArg op hH).trans (op_unop x)
  rw [← hHx] at hx ⊢
  let U := (Finset.range (g.natDegree + 1)).inf fun j =>
    LinearMap.ker (ext hι (g.coeff j) * H)
  have hU : IsEssential U :=
    FPFDeltaStar.isEssential_finset_inf _ _ fun j _ => essential_ext_mul hι (hx j)
  have hW := essential_inf hU (essential_comap H hι.essential_range)
  have hker : IsEssential (LinearMap.ker H) := hW.mono fun y hy => by
    obtain ⟨r, hr⟩ := hy.2
    have hcoeff (j : ℕ) : r * g.coeff j = 0 := by
      by_cases hj : j ≤ g.natDegree
      · have hm : y ∈ LinearMap.ker (ext hι (g.coeff j) * H) :=
          (Finset.inf_le (Finset.mem_range.mpr (by omega)) : U ≤ _) hy.1
        have hy₀ : ext hι (g.coeff j) (H y) = 0 := hm
        exact hι.injective_map (by rw [← ext_apply hι _ r, hr, hy₀, map_zero])
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj), mul_zero]
    change H y = 0
    rw [← hr, hno r hcoeff, map_zero]
  exact congrArg op (Ideal.Quotient.eq_zero_iff_mem.mpr (QCNonIBN.mem_singularIdeal.mpr hker))

end Hull

open HullSemisimpleRep in
private theorem mccoy_left {R : Type u} [Ring R]
    (hsemi : P_32 R) (hdim : P_85.left R) : P_156.left R := by
  classical
  intro f g hf _ hfg
  by_contra! hn
  have hno (r : R) (hr : ∀ j, r * g.coeff j = 0) : r = 0 := by
    by_contra hr₀
    apply hn r hr₀
    ext j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero, hr]
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let Q := (QuotientEnd R E)ᵐᵒᵖ
  let : IsSemisimpleRing Q := isSemisimpleRing_mulOpposite_iff.mpr (isSemisimpleRing hι hdim)
  let n := f.natDegree + 1
  let m := n + g.natDegree
  let A : Matrix (Fin n) (Fin m) (Module.End R E)ᵐᵒᵖ :=
    Matrix.of fun i j => if (i : ℕ) ≤ j then op (ext hι (g.coeff (j - i))) else 0
  let C : Matrix (Fin n) (Fin m) Q := A.map residue
  have hC : C = Matrix.of (fun (i : Fin n) (j : Fin m) =>
      if (i : ℕ) ≤ j then rep hι (g.coeff (j - i)) else 0) := by
    ext i j
    change residue (if (i : ℕ) ≤ j then op (ext hι (g.coeff (j - i))) else 0) = _
    by_cases h : (i : ℕ) ≤ j <;> simp [h, residue, rep]
  have hCinj : Function.Injective C.vecMulLinear := by
    rw [hC]
    exact matrix_vecMul_injective (rep hι) (insertion_rep hι hsemi) g (commonKernel_rep hι g hno) n
  obtain ⟨L, hL⟩ := (Module.injective_of_isSemisimpleRing Q (Fin n → Q)).out
    C.vecMulLinear hCinj LinearMap.id
  let B : Matrix (Fin m) (Fin n) Q := LinearMap.toMatrixRight' L
  have hAB : C * B = 1 := by
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one]
    apply LinearMap.ext
    intro x
    change (LinearMap.toMatrixRight'.symm (LinearMap.toMatrixRight' L)) (C.vecMulLinear x) = x
    rw [LinearEquiv.symm_apply_apply]
    exact hL x
  have hAinj := matrixAction_injective A B hAB
  let v : Fin n → E := fun i => ι (f.coeff i)
  have hvA : matrixAction A v = 0 := by
    ext j
    have hcoeff : (f * g).coeff j = 0 := by rw [hfg, Polynomial.coeff_zero]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    let t (i : ℕ) : R := if i ≤ j then f.coeff i * g.coeff (j - i) else 0
    have ht₁ : ∑ i ∈ Finset.range ((j : ℕ) + 1), t i = 0 := by
      rw [← hcoeff]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [t, Nat.le_of_lt_succ (Finset.mem_range.mp hi)]
    have ht₂ : ∑ i ∈ Finset.range n, t i = 0 := by
      have h1 : ∑ i ∈ Finset.range n, t i =
          ∑ i ∈ Finset.range (max n ((j : ℕ) + 1)), t i := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left n _)) fun i _ hi => ?_
        have hdeg : f.natDegree < i := by simpa [n] using hi
        simp [t, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
      have h2 : ∑ i ∈ Finset.range ((j : ℕ) + 1), t i =
          ∑ i ∈ Finset.range (max n ((j : ℕ) + 1)), t i :=
        Finset.sum_subset (Finset.range_mono (le_max_right n _)) fun i _ hi => by
          simp [t, show ¬ i ≤ (j : ℕ) by simpa using hi]
      exact h1.trans (h2.symm.trans ht₁)
    have hsum : ∑ i : Fin n, t i = 0 := by
      rw [Finset.sum_fin_eq_sum_range, ← ht₂]
      exact Finset.sum_congr rfl fun i hi => by simp [show i < n from Finset.mem_range.mp hi]
    rw [matrixAction_apply, Pi.zero_apply]
    have hterm (i : Fin n) : unop (A i j) (v i) = ι (t i) := by
      simp only [A, Matrix.of_apply, v, t]
      split_ifs <;> simp [ext_apply]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← map_sum, hsum, map_zero]
  have hv0 : v = 0 := hAinj (hvA.trans (map_zero _).symm)
  apply hf
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < n
  · apply hι.injective_map
    rw [map_zero]
    exact congrFun hv0 ⟨j, hj⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [n] using hj)

end FiniteUniformMcCoy

/-- Semicommutative rings of finite left uniform dimension are left McCoy. -/
theorem T_101422_left {R : Type u} [Ring R] (hsemi : P_32 R) (hdim : P_85.left R) :
    P_156.left R :=
  FiniteUniformMcCoy.mccoy_left hsemi hdim

/-- Semicommutative rings of finite right uniform dimension are right McCoy. -/
@[dart_ring_theorem]
theorem T_101422 {R : Type u} [Ring R] : P_32 R ∧ P_85.right R → P_156.right R :=
  fun ⟨hsemi, hdim⟩ => T_101422_left (R := Rᵐᵒᵖ) (P_32.symmetric hsemi) hdim

end DartLean
