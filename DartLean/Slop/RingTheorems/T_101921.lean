module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.Socle.MarkovMaxPICoreLocal
public import DartLean.Slop.RingTheorems.T_100470

@[expose] public section

universe u

namespace DartLean

/-! # `T_101921` — serial (L) ∧ nil radical ⟺ serial (L) ∧ strongly π-regular

A left serial ring with nil Jacobson radical is strongly π-regular; the converse (`P_45 ⟹ P_22`)
holds in every ring (`P_22_of_P_45`).

No published source is known for a strong π-regularity result for left serial rings; the proof is
this project's own.  It rests on **Fisher–Snider** (J. W. Fisher, R. L. Snider, *On the von
Neumann regularity of rings with regular prime factor rings*, Pacific J. Math. **54** (1974),
Theorem 2.1; here `FisherSnider.P_45_of_forall_isPrimeIdeal`): a ring is strongly π-regular as
soon as every prime factor ring is.

**Proof.**  Let `R = ⊕ R eᵢ` with every `R eᵢ` uniserial (so each nonzero `eᵢ` is a local
idempotent) and `J(R)` nil, and let `Q = R ⧸ P` for a prime ideal `P`.  The images `ēᵢ` form a
complete family of orthogonal idempotents of `Q` with every `Q ēᵢ` uniserial.
1. Every element `y` of a corner `ēᵢ Q ēᵢ` is nilpotent or invertible in the corner: lift it to
   `eᵢ r eᵢ`, which lies in `J(R)` (hence is nilpotent) or is invertible in `eᵢ R eᵢ`.
2. A corner element `z` with `z² = 0` is `0`: for `g ∈ ēQē` compare `Q z g` and `Q z` in the
   uniserial `Q ē`.  Either `z g = c z`, or `z = b z g` with `b ∈ ēQē`; a nilpotent `b` gives
   `z = bᵐ z gᵐ = 0`, an invertible one `z g = b⁻¹ z`.  In all cases `z g z = 0`, so `z Q z = 0`
   and `z = 0` since `Q` is prime.  Hence every nilpotent corner element is `0` (pass to the last
   nonzero power), and each nonzero `ēᵢ` is a local idempotent with `ēᵢ J(Q) ēᵢ = 0`.
3. `J(Q) = 0`: for `x = ēₐ j ē_b` with `j ∈ J(Q)`, `x s x = x (ē_b s ēₐ x)` and `ē_b s ēₐ x ∈
   ē_b J(Q) ē_b = 0`, so `x = 0` by primeness.  As `Q ⧸ J(Q)` is semisimple
   (`isSemisimpleRing_quotient_of_sum_local`), `Q` is semisimple, hence Artinian, hence strongly
   π-regular.
-/

namespace SerialSPR

open NoethSerial

section Generic

variable {A : Type*} [Ring A]

/-- Every element of the corner `f A f` is nilpotent or invertible in the corner. -/
def NilOrUnit (f : A) : Prop :=
  ∀ y : A, f * y = y → y * f = y →
    IsNilpotent y ∨ ∃ b : A, f * b = b ∧ b * f = b ∧ b * y = f ∧ y * b = f

theorem eq_pow_mul_mul_pow {b x g : A} (h : x = b * x * g) (k : ℕ) :
    x = b ^ k * x * g ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc x = b * x * g := h
      _ = b * (b ^ k * x * g ^ k) * g := by rw [← ih]
      _ = b ^ (k + 1) * x * g ^ (k + 1) := by
        rw [pow_succ' b, pow_succ g]; simp only [mul_assoc]

/-- In a semiprime ring, a square-zero element of the corner `f A f` (with `A f` uniserial and
the corner nil-or-unit) is zero. -/
theorem sq_zero_eq_zero (hsp : ∀ x : A, (∀ s, x * s * x = 0) → x = 0) {f : A}
    (hf : IsIdempotentElem f) (hcu : CU f) (hd : NilOrUnit f) {z : A} (hfz : f * z = z)
    (hzf : z * f = z) (hzz : z * z = 0) : z = 0 := by
  refine hsp z fun s => ?_
  obtain ⟨g, hg⟩ : ∃ g, g = f * s * f := ⟨_, rfl⟩
  have hzg : z * s * z = z * g * z := by
    calc z * s * z = z * f * s * (f * z) := by rw [hzf, hfz]
      _ = z * g * z := by rw [hg]; simp only [mul_assoc]
  rw [hzg]
  have hgf : z * g * f = z * g := by rw [hg]; simp only [mul_assoc, hf.eq]
  rcases hcu (z * g) z hgf hzf with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [hc, mul_assoc, hzz, mul_zero]
  · obtain ⟨b, hb⟩ : ∃ b, b = f * c * f := ⟨_, rfl⟩
    have hbz : z = b * z * g := by
      calc z = f * z := hfz.symm
        _ = f * (c * (z * g)) := by rw [← hc]
        _ = f * c * (f * z) * g := by rw [hfz]; simp only [mul_assoc]
        _ = b * z * g := by rw [hb]; simp only [mul_assoc]
    rcases hd b (by rw [hb, ← mul_assoc, ← mul_assoc, hf.eq])
      (by rw [hb, mul_assoc, hf.eq]) with ⟨m, hm⟩ | ⟨b', -, -, hb'b, -⟩
    · have : z = 0 := by rw [eq_pow_mul_mul_pow hbz m, hm, zero_mul, zero_mul]
      rw [this, zero_mul, zero_mul]
    · have : z * g = b' * z := by
        calc z * g = f * (z * g) := by rw [← mul_assoc, hfz]
          _ = b' * (b * z * g) := by rw [← hb'b]; simp only [mul_assoc]
          _ = b' * z := by rw [← hbz]
      rw [this, mul_assoc, hzz, mul_zero]

/-- In a semiprime ring, a nilpotent element of the corner `f A f` (with `A f` uniserial and the
corner nil-or-unit) is zero. -/
theorem nilpotent_eq_zero (hsp : ∀ x : A, (∀ s, x * s * x = 0) → x = 0) {f : A}
    (hf : IsIdempotentElem f) (hcu : CU f) (hd : NilOrUnit f) {y : A} (hfy : f * y = y)
    (hyf : y * f = y) (hy : IsNilpotent y) : y = 0 := by
  obtain ⟨n, hn⟩ := hy
  have key : ∀ k : ℕ, y ^ (k + 1) = 0 → y = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      obtain ⟨h1, h2⟩ := corner_pow hfy hyf k
      refine sq_zero_eq_zero hsp hf hcu hd h1 h2 ?_
      rw [← pow_add, show k + 1 + (k + 1) = (k + 1 + 1) + k by omega, pow_add, hk, zero_mul]
  rcases n with _ | n
  · rw [pow_zero] at hn
    calc y = 1 * y := (one_mul y).symm
      _ = 0 := by rw [hn, zero_mul]
  · exact key n hn

/-- Under the hypotheses of `nilpotent_eq_zero`, every element of the corner is `0` or invertible
in the corner. -/
theorem zero_or_unit (hsp : ∀ x : A, (∀ s, x * s * x = 0) → x = 0) {f : A}
    (hf : IsIdempotentElem f) (hcu : CU f) (hd : NilOrUnit f) {y : A} (hfy : f * y = y)
    (hyf : y * f = y) : y = 0 ∨ ∃ b : A, f * b = b ∧ b * f = b ∧ b * y = f ∧ y * b = f := by
  rcases hd y hfy hyf with hy | hy
  · exact Or.inl (nilpotent_eq_zero hsp hf hcu hd hfy hyf hy)
  · exact Or.inr hy

/-- A semiprime ring with a complete family of orthogonal idempotents `eᵢ`, each `A eᵢ` uniserial
with nil-or-unit corner, is (left) Artinian. -/
theorem isArtinianRing_of_family (hsp : ∀ x : A, (∀ s, x * s * x = 0) → x = 0)
    {ι : Type*} [Fintype ι] {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    (hcu : ∀ i, CU (e i)) (hd : ∀ i, NilOrUnit (e i)) : IsArtinianRing A := by
  classical
  -- corner elements in the radical vanish
  have hJc : ∀ i (y : A), e i * y = y → y * e i = y → y ∈ Ring.jacobson A → y = 0 := by
    intro i y h1 h2 hJ
    rcases zero_or_unit hsp (he.idem i) (hcu i) (hd i) h1 h2 with h0 | ⟨b, -, -, hby, -⟩
    · exact h0
    · have heJ : e i ∈ Ring.jacobson A := by rw [← hby]; exact (Ring.jacobson A).mul_mem_left b hJ
      have := eq_zero_of_isIdempotentElem_of_mem_jacobson (he.idem i) heJ
      rw [← h1, this, zero_mul]
  have hJ : Ring.jacobson A = ⊥ := by
    refine eq_bot_iff.mpr fun j hj => ?_
    have hent : ∀ a b, e a * j * e b = 0 := by
      intro a b
      refine hsp _ fun s => ?_
      have hz := hJc b (e b * s * (e a * j * e b))
        (by simp only [← mul_assoc, (he.idem b).eq])
        (by simp only [mul_assoc, (he.idem b).eq])
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hj)))
      calc e a * j * e b * s * (e a * j * e b)
          = e a * j * (e b * s * (e a * j * e b)) := by simp only [mul_assoc]
        _ = 0 := by rw [hz, mul_zero]
    have : j = ∑ a, ∑ b, e a * j * e b := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, he.complete, one_mul, mul_one]
    rw [Submodule.mem_bot, this]
    simp [hent]
  have hloc : ∀ a ∈ (Finset.univ.val.map e).toList, a = 0 ∨ IsLocalIdempotent a := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp ha)
    by_cases h0 : e i = 0
    · exact Or.inl h0
    refine Or.inr ⟨he.idem i, h0, fun y h1 h2 => ?_⟩
    rcases zero_or_unit hsp (he.idem i) (hcu i) (hd i) h1 h2 with rfl | hy
    · exact Or.inl (Ring.jacobson A).zero_mem
    · obtain ⟨b, h1, h2, h3, h4⟩ := hy
      exact Or.inr ⟨b, h1, h2, h4, h3⟩
  have hsum : (Finset.univ.val.map e).toList.sum = 1 := by
    rw [Multiset.sum_toList]; exact he.complete
  have := isSemisimpleRing_quotient_of_sum_local hloc hsum
  have hsurj : Function.Surjective
      ((RingEquiv.quotientBot A).toRingHom.comp (Ideal.quotEquivOfEq hJ).toRingHom) :=
    ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot A)).surjective
  exact hsurj.isArtinianRing

end Generic

variable {R : Type u} [Ring R]

/-- Uniseriality of `R e` passes to quotients. -/
theorem cu_map {S : Type*} [Ring S] (φ : R →+* S) (hφ : Function.Surjective φ) {e : R}
    (he : IsIdempotentElem e) (h : CU e) : CU (φ e) := by
  intro u v hu hv
  obtain ⟨u', rfl⟩ := hφ u
  obtain ⟨v', rfl⟩ := hφ v
  have hu'' : φ (u' * e) = φ u' := by rw [map_mul, hu]
  have hv'' : φ (v' * e) = φ v' := by rw [map_mul, hv]
  have hue : u' * e * e = u' * e := by rw [mul_assoc, he.eq]
  have hve : v' * e * e = v' * e := by rw [mul_assoc, he.eq]
  rcases h _ _ hue hve with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨φ r, by rw [← hu'', hr, map_mul, hv'']⟩
  · exact Or.inr ⟨φ r, by rw [← hv'', hr, map_mul, hu'']⟩

/-- **Left serial with nil radical ⟹ strongly π-regular.** -/
theorem P_45_of_P_77_left_of_P_22 (h77 : P_77.left R) (h22 : P_22 R) : P_45 R := by
  obtain ⟨κ, _, x, hx, hcu⟩ := exists_family_left h77
  refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hP => ?_
  set π := P.ringCon.mk' with hπ
  have hπs : Function.Surjective π := P.ringCon.mk'_surjective
  have hsp : ∀ y : P.ringCon.Quotient, (∀ s, y * s * y = 0) → y = 0 := by
    intro y hy
    obtain ⟨a, rfl⟩ := hπs y
    have hmem : ∀ r, a * r * a ∈ P := fun r => by
      rw [← MarkovMaxPI.mk'_eq_zero_iff, map_mul, map_mul]; exact hy (π r)
    rcases hP.2 a a hmem with h | h <;> exact (MarkovMaxPI.mk'_eq_zero_iff P a).mpr h
  have hd : ∀ l, NilOrUnit (π (x l)) := by
    intro l y h1 h2
    by_cases h0 : x l = 0
    · left; refine ⟨1, ?_⟩; rw [pow_one, ← h1, h0, map_zero, zero_mul]
    have hloc : IsLocalIdempotent (x l) :=
      isLocalIdempotent_of_chain (hx.idem l) h0
        (SerialHelpers.chain_of_cu (hx.idem l) (hcu l))
    obtain ⟨r, rfl⟩ := hπs y
    have hd : π (x l * r * x l) = π r := by rw [map_mul, map_mul, h1, h2]
    rcases hloc.mem_jacobson_or_isUnit (x l * r * x l)
      (by simp only [← mul_assoc, (hx.idem l).eq]) (by simp only [mul_assoc, (hx.idem l).eq])
      with hJ | ⟨b, hb1, hb2, hb3, hb4⟩
    · left; rw [← hd]; exact (h22 _ hJ).map π
    · right
      refine ⟨π b, by rw [← map_mul, hb1], by rw [← map_mul, hb2], ?_, ?_⟩
      · rw [← hd, ← map_mul, hb4]
      · rw [← hd, ← map_mul, hb3]
  have : IsArtinianRing P.ringCon.Quotient :=
    isArtinianRing_of_family hsp (hx.map π) (fun l => cu_map π hπs (hx.idem l) (hcu l)) hd
  exact MarkovMaxPICore.P_148_left_and_P_45_of_isArtinianRing.2

end SerialSPR

open SerialSPR

/-- **T_101921**: serial (L) ∧ nil radical ⟺ serial (L) ∧ strongly π-regular. -/
@[dart_ring_theorem]
theorem T_101921 (R : Type u) [Ring R] : P_77.left R ∧ P_22 R ↔ P_77.left R ∧ P_45 R :=
  ⟨fun ⟨h77, h22⟩ => ⟨h77, P_45_of_P_77_left_of_P_22 h77 h22⟩,
    fun ⟨h77, h45⟩ => ⟨h77, AbelianQDStronglyPiRegular.P_22_of_P_45 h45⟩⟩

/-- **T_101921**, mirror: serial (R) ∧ nil radical ⟺ serial (R) ∧ strongly π-regular. -/
theorem T_101921_right (R : Type u) [Ring R] : P_77.right R ∧ P_22 R ↔ P_77.right R ∧ P_45 R := by
  rw [P_22.symmetric_iff' R, P_45.symmetric_iff' R]
  exact T_101921 Rᵐᵒᵖ

end DartLean
