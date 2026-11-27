module

public import DartLean.Slop.Injectivity.PInjectiveAnnihilatorACC
public import DartLean.Slop.Injectivity.PInjectiveArtinian
public import DartLean.Slop.Injectivity.IkedaDuality
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101384` — ACC on left annihilators ∧ right P-injective ⟹ nilpotent Jacobson radical

**Statement** (`T_101384/LOG.yaml`, side codes `2:89 ∧ 3:95 ⟹ 0:21`): if `R` has the ACC on
**left** annihilators and is **right** P-injective, then `J(R)` is nilpotent.  The rule is
`symmetric: false`; its mirror `3:89 ∧ 2:95 ⟹ 0:21` is `T_101384_mirror`.

Write `ℓ`, `r` for left/right annihilators.  Right P-injectivity is used only as
`ℓ r(a) = R a`, i.e. `r(a) ⊆ r(b) ⟹ b ∈ R a` (`exists_eq_mul_of_rightAnn_le`).

**Proof.**  Put `Qₙ = r(Jⁿ)` (`AccLeftPInjRight.Q`).

1. *Finite-tuple bound* (`finite_bound`, valid for any two-sided ideal `I`): if
   `s₁, …, s_k ∈ r(Iᵈ)` then `ℓ r({s₁,…,s_k}) ⊆ r(I^{kd})`.  Induct on `k`; for
   `x ∈ ℓ(r(F) ∩ r(s))` and `u ∈ r(F)` one has `r(s u) ⊆ r(x u)`, so `x u ∈ R s u ⊆ r(Iᵈ)`;
   hence `a x ∈ ℓ r(F)` for every `a ∈ Iᵈ`, and the induction hypothesis gives `I^{kd} x = 0`.
2. *Stabilization* (`exists_stable`): with `U = ⋃ₙ Qₙ`, the ACC on left annihilators gives a
   finite `F ⊆ U` with `r(F) = r(U)` (`exists_finset_rightAnnihilator_eq`); then
   `U ⊆ ℓ r(U) = ℓ r(F) ⊆ Q_{|F| d}`, so `Qₙ ⊆ Q_M` for all `n`.
3. *Socle step* (`PInjACC.exists_minL`, N–Y Lemma 8.6(2) mirrored): every `z ≠ 0` has a right
   multiple `z y ≠ 0` with `R z y` minimal, hence `J z y = 0` (`jacobson_mul_eq_zero`).
4. *Johns-type finish* (`isNilpotent_jacobson`): with `N = M + 1`, `Q_{2N} = Q_N`.  If `J^N ≠ 0`
   choose `x ∉ Q_N` with `ℓ(x)` maximal.  Then `x ∉ Q_{2N}`, so `a b x ≠ 0` for some
   `a, b ∈ J^N`; step 3 gives `y'` with `J b x y' = 0`, `b x y' ≠ 0`.  Then `x y' ∉ Q_N` and
   `a b ∈ ℓ(x y') ∖ ℓ(x)`, contradicting maximality.

**Literature.**  Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Prop. 5.15 (with Thm 5.14
and the Mewborn–Winton lemma 3.29) proves `J` nilpotent for right P-injective rings with the ACC
on **right** annihilators, i.e. the same-side version (in this repo
`isNilpotent_jacobson_of_pInjective`, mirrored).  A search of Nicholson–Yousif (1995, 2003),
Johns (1977, 1981) and Gómez Pardo–Guil Asensio (1998) found no statement of this mixed-side
version; the finite-tuple bound in step 1 is this project's argument.
-/

namespace AccLeftPInjRight

variable {R : Type u} [Ring R]

/-- `Q I n x` says `x ∈ r(Iⁿ)`. -/
def Q (I : Ideal R) (n : ℕ) (x : R) : Prop := ∀ a ∈ I ^ n, a * x = 0

theorem Q_mono (I : Ideal R) {m n : ℕ} (h : m ≤ n) {x : R} (hx : Q I m x) : Q I n x :=
  fun a ha => hx a (Ideal.pow_le_pow_right h ha)

theorem Q_add (I : Ideal R) [I.IsTwoSided] {m n : ℕ} {x : R}
    (h : ∀ b ∈ I ^ m, ∀ a ∈ I ^ n, b * (a * x) = 0) : Q I (m + n) x := by
  intro c hc
  rw [Ideal.IsTwoSided.pow_add] at hc
  refine Submodule.mul_induction_on hc (fun b hb a ha => ?_) (fun y z hy hz => ?_)
  · rw [mul_assoc]; exact h b hb a ha
  · rw [add_mul, hy, hz, add_zero]

section

variable (hpinj : ∀ a b : R, (∀ v : R, a * v = 0 → b * v = 0) → ∃ c : R, b = c * a)
include hpinj

/-- **Finite-tuple bound**: if every member of the finite set `F` lies in `r(Iᵈ)`, then
`ℓ r(F) ⊆ r(I^{|F| d})`. -/
theorem finite_bound (I : Ideal R) [I.IsTwoSided] (d : ℕ) (F : Finset R) :
    (∀ s ∈ F, Q I d s) → ∀ x : R, (∀ v : R, (∀ s ∈ F, s * v = 0) → x * v = 0) →
      Q I (F.card * d) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro _ x hx a _
    have := hx 1 (by simp)
    rw [mul_one] at this
    rw [this, mul_zero]
  | insert s F hsF ih =>
    intro hF x hx
    rw [Finset.card_insert_of_notMem hsF, add_mul, one_mul]
    have hs : Q I d s := hF s (Finset.mem_insert_self s F)
    have hF' : ∀ t ∈ F, Q I d t := fun t ht => hF t (Finset.mem_insert_of_mem ht)
    refine Q_add I (fun b hb a ha => ?_)
    refine ih hF' (a * x) (fun u hu => ?_) b hb
    obtain ⟨c, hc⟩ := hpinj (s * u) (x * u) (fun v hv => by
      have := hx (u * v) (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rw [← mul_assoc]; exact hv
        · rw [← mul_assoc, hu t ht, zero_mul])
      rw [← mul_assoc] at this
      exact this)
    rw [mul_assoc, hc]
    have h0 := hs (a * c) (Ideal.mul_mem_right c _ ha)
    calc a * (c * (s * u)) = a * c * s * u := by simp only [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]

/-- **Stabilization of `r(Iⁿ)`**: under the ACC on left annihilators there is `M` with
`r(Iⁿ) ⊆ r(I^M)` for every `n`. -/
theorem exists_stable (hacc : P_89.left R) (I : Ideal R) [I.IsTwoSided] :
    ∃ M : ℕ, ∀ n x, Q I n x → Q I M x := by
  classical
  obtain ⟨F, hFU, hFeq⟩ := exists_finset_rightAnnihilator_eq hacc {x | ∃ n, Q I n x}
  have hFU' : ∀ s ∈ F, ∃ n, Q I n s := fun s hs => hFU hs
  choose! g hg using hFU'
  have hF : ∀ s ∈ F, Q I (F.sup g) s := fun s hs => Q_mono I (Finset.le_sup hs) (hg s hs)
  refine ⟨F.card * F.sup g, fun n x hx => finite_bound hpinj I _ F hF x fun v hv => ?_⟩
  have hv' : v ∈ rightAnnihilator (F : Set R) := mem_rightAnnihilator.mpr fun s hs => hv s hs
  rw [hFeq] at hv'
  exact (mem_rightAnnihilator.mp hv') x ⟨n, hx⟩

end

/-- The Jacobson radical kills a generator of a minimal left ideal. -/
theorem jacobson_mul_eq_zero {w : R} (hw : PInjACC.MinL w) {j : R} (hj : j ∈ Ring.jacobson R) :
    j * w = 0 := by
  by_contra h
  obtain ⟨s, hs⟩ := hw.2 j h
  have hu := isUnit_one_sub_of_mem_jacobson (Ideal.mul_mem_left _ s hj)
  apply hw.1
  have : (1 - s * j) * w = 0 := by rw [sub_mul, one_mul, mul_assoc, ← hs, sub_self]
  exact hu.mul_right_eq_zero.mp this

/-- **Core of T_101384**: the ACC on left annihilators plus `ℓ r(a) = R a` for all `a` make the
Jacobson radical nilpotent. -/
theorem isNilpotent_jacobson
    (hpinj : ∀ a b : R, (∀ v : R, a * v = 0 → b * v = 0) → ∃ c : R, b = c * a)
    (hacc : P_89.left R) : IsNilpotent (Ring.jacobson R) := by
  classical
  set J := Ring.jacobson R
  obtain ⟨M, hM⟩ := exists_stable hpinj hacc J
  set N := M + 1 with hNdef
  have hstab : ∀ x, Q J (N + N) x → Q J N x := fun x hx => Q_mono J (by omega) (hM _ x hx)
  have hwf := wellFoundedGT_leftAnnihilatorPoset hacc
  by_contra hne
  have h1 : ¬ Q J N 1 := by
    intro h
    apply hne
    refine ⟨N, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    simpa using h a ha
  let G : Set (LeftAnnihilatorPoset R) :=
    {L | ∃ x : R, ¬ Q J N x ∧ L.val = leftAnnihilator {x}}
  obtain ⟨m, ⟨x, hxQ, hm⟩, hmax⟩ :=
    (@wellFounded_gt _ _ hwf).has_min G ⟨⟨leftAnnihilator {1}, _, rfl⟩, 1, h1, rfl⟩
  have h2 : ¬ Q J (N + N) x := fun h => hxQ (hstab x h)
  have hex : ∃ a ∈ J ^ N, ∃ b ∈ J ^ N, a * (b * x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h2 (Q_add J hcon)
  obtain ⟨a, ha, b, hb, habx⟩ := hex
  have hbx : b * x ≠ 0 := fun h => habx (by rw [h, mul_zero])
  obtain ⟨y', hy'⟩ := PInjACC.exists_minL hwf hpinj hbx
  have hN1 : J ^ N ≤ J := Ideal.pow_le_self (by omega)
  have hkill : a * (b * x * y') = 0 := jacobson_mul_eq_zero hy' (hN1 ha)
  apply hmax ⟨leftAnnihilator {x * y'}, _, rfl⟩
    ⟨x * y', fun h => hy'.1 (by rw [mul_assoc]; exact h b hb), rfl⟩
  change m.val < leftAnnihilator {x * y'}
  rw [hm]
  refine lt_of_le_of_ne (fun v hv => ?_) fun heq => ?_
  · rw [mem_leftAnnihilator_singleton] at hv ⊢
    rw [← mul_assoc, hv, zero_mul]
  · have hab : a * b ∈ leftAnnihilator {x * y'} := by
      rw [mem_leftAnnihilator_singleton]
      simpa only [mul_assoc] using hkill
    rw [← heq, mem_leftAnnihilator_singleton] at hab
    exact habx (by rwa [mul_assoc] at hab)

end AccLeftPInjRight

variable {R : Type u} [Ring R]

/-- **T_101384** (`2:89 ∧ 3:95 ⟹ 0:21`): *ACC on left annihilators ∧ right P-injective ⟹ the
Jacobson radical is nilpotent.* -/
@[dart_ring_theorem]
theorem T_101384 : P_89.left R ∧ P_95.right R → P_21 R := fun ⟨h89, h95⟩ =>
  AccLeftPInjRight.isNilpotent_jacobson (fun _ _ hab => exists_eq_mul_of_rightAnn_le h95 hab) h89

/-- **T_101384, mirror** (`3:89 ∧ 2:95 ⟹ 0:21`). -/
theorem T_101384_mirror : P_89.right R ∧ P_95.left R → P_21 R := fun ⟨h89, h95⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_21).mpr
    (AccLeftPInjRight.isNilpotent_jacobson (PInjACC.hpinj_op h95) h89)

end DartLean
