module

public import DartLean.Slop.Distributive.McCoyRules
public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.RingProperties.P_36.Def
public import DartLean.Slop.Distributive.SymmetricDistributiveACCP
public import DartLean.Slop.RingTheorems.T_100875

@[expose] public section

/-! # Saturation, maximal powers and symmetric quotients in a left distributive ring

Saturation at a maximal left ideal of a distributive ring; powers of a non-idempotent maximal
left ideal; the completely prime intersection and the smallest ideal with symmetric quotient
(the symmetry kernel).
-/

universe u


namespace DartLean.DistributiveSemiNoetherian

open DistributiveArmendariz

variable {R : Type u} [Ring R] {M : Ideal R}

theorem mem_or_mem (h : SatData M) {a b : R} (hab : a * b ∈ M) : a ∈ M ∨ b ∈ M := by
  by_contra! h'
  exact h.mul h'.1 h'.2 hab

/-- Left saturation by elements outside the two-sided maximal ideal. -/
def saturate (h : SatData M) (I : Ideal R) : Ideal R where
  carrier := {x | ∃ s ∉ M, s * x ∈ I}
  zero_mem' := ⟨1, h.one, by simp⟩
  add_mem' := by
    rintro a b ⟨s, hs, hsa⟩ ⟨t, ht, htb⟩
    obtain ⟨u, v, hu, huv⟩ := h.ore s t ht
    refine ⟨u * s, h.mul hu hs, ?_⟩
    rw [mul_add, mul_assoc u s a, huv, mul_assoc]
    exact I.add_mem (I.mul_mem_left u hsa) (I.mul_mem_left v htb)
  smul_mem' r a := by
    rintro ⟨s, hs, hsa⟩
    obtain ⟨u, v, hu, huv⟩ := h.ore r s hs
    refine ⟨u, hu, ?_⟩
    rw [smul_eq_mul, ← mul_assoc, huv, mul_assoc]
    exact I.mul_mem_left v hsa

theorem le_saturate (h : SatData M) (I : Ideal R) : I ≤ saturate h I :=
  fun x hx => ⟨1, h.one, by simpa using hx⟩

theorem saturate_mono (h : SatData M) {I J : Ideal R} (hle : I ≤ J) :
    saturate h I ≤ saturate h J := fun _ ⟨s, hs, hx⟩ => ⟨s, hs, hle hx⟩

theorem saturate_of_mul_mem {h : SatData M} {I : Ideal R} {s x : R}
    (hs : s ∉ M) (hx : s * x ∈ saturate h I) : x ∈ saturate h I := by
  obtain ⟨t, ht, he⟩ := hx
  exact ⟨t * s, h.mul ht hs, by rwa [mul_assoc]⟩

instance saturate_isTwoSided (h : SatData M) (I : Ideal R) [I.IsTwoSided] :
    (saturate h I).IsTwoSided :=
  ⟨fun {x} r ⟨s, hs, hx⟩ => ⟨s, hs, by rw [← mul_assoc]; exact I.mul_mem_right r hx⟩⟩

theorem saturate_le_maximal (h : SatData M) {I : Ideal R} (hI : I ≤ M) :
    saturate h I ≤ M := fun _ ⟨_, hs, hx⟩ => (mem_or_mem h (hI hx)).resolve_left hs

theorem saturate_eq_top (h : SatData M) {I : Ideal R} (hI : ¬ I ≤ M) : saturate h I = ⊤ := by
  obtain ⟨s, hs, hsm⟩ := IsConcreteLE.not_le_iff_exists.mp hI
  exact (Ideal.eq_top_iff_one _).mpr ⟨s, hsm, by simpa using hs⟩

theorem le_of_forall_saturate (hd : P_104.left R) {I J : Ideal R}
    (hle : ∀ M : Ideal R, ∀ hM : M.IsMaximal, I ≤ saturate (satData hd hM) J) : I ≤ J := by
  intro x hx
  let L : Ideal R := Submodule.comap (LinearMap.mulRight R x) J
  by_contra h
  have hL : L ≠ ⊤ := by
    intro ht
    have h1 : (1 : R) ∈ L := ht ▸ Submodule.mem_top
    exact h (by simpa [L] using h1)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
  obtain ⟨s, hs, hsx⟩ := hle M hM hx
  exact hs (hLM (show s ∈ L from hsx))

/-- A comparison after saturation persists on multiplying the right-hand factor. -/
theorem mul_le_saturate_of_left (h : SatData M) {I J D : Ideal R}
    (hle : I ≤ saturate h J) : I * D ≤ saturate h (J * D) := by
  apply Ideal.mul_le.mpr
  intro x hx a ha
  obtain ⟨s, hs, hsx⟩ := hle hx
  exact ⟨s, hs, by rw [← mul_assoc]; exact Ideal.mul_mem_mul hsx ha⟩

/-- A comparison after saturation persists on multiplying on the left when the Ore
crossing preserves the left factor. -/
theorem mul_le_saturate_of_right (h : SatData M) {I J D : Ideal R}
    (hcross : ∀ a ∈ D, ∀ s ∉ M, ∃ t ∉ M, ∃ b ∈ D, t * a = b * s)
    (hle : I ≤ saturate h J) : D * I ≤ saturate h (D * J) := by
  apply Ideal.mul_le.mpr
  intro a ha x hx
  obtain ⟨s, hs, hsx⟩ := hle hx
  obtain ⟨t, ht, b, hb, he⟩ := hcross a ha s hs
  exact ⟨t, ht, by rw [← mul_assoc, he, mul_assoc]; exact Ideal.mul_mem_mul hb hsx⟩

/-- A reversible quotient supplies an Ore crossing preserving its defining ideal. -/
theorem cross_of_reversible (h : SatData M) {D : Ideal R}
    (hrev : ∀ {x y : R}, x * y ∈ D → y * x ∈ D)
    (a : R) (ha : a ∈ D) (s : R) (hs : s ∉ M) :
    ∃ t ∉ M, ∃ b ∈ D, t * a = b * s := by
  obtain ⟨t, b, ht, he⟩ := h.ore a s hs
  exact ⟨s * t, h.mul hs ht, s * b, hrev (he ▸ D.mul_mem_left t ha),
    by rw [mul_assoc, he, mul_assoc]⟩

theorem le_of_saturate_le (h : SatData M) {I J : Ideal R} (hle : I ≤ saturate h J) :
    saturate h I ≤ saturate h J := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := hx
  exact saturate_of_mul_mem hs (hle hsx)

end DartLean.DistributiveSemiNoetherian


namespace DartLean.DistributiveSemiNoetherian

open DistributiveArmendariz

variable {R : Type u} [Ring R] {M : Ideal R} (h : SatData M)

theorem exists_mul_sub_one_mem (hM : M.IsMaximal) {s : R} (hs : s ∉ M) :
    ∃ r : R, 1 - r * s ∈ M := by
  have ht : M ⊔ Ideal.span {s} = ⊤ := hM.out.2 _ (lt_of_le_of_ne le_sup_left
    fun he => hs (he ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self s)))
  obtain ⟨m, hm, z, hz, he⟩ := Submodule.mem_sup.mp (ht ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨r, by rw [← he, add_sub_cancel_right]; exact hm⟩

include h

theorem left_pow_cancel (hM : M.IsMaximal) {s : R} (hs : s ∉ M) {x : R}
    (n : ℕ) (hx : s * x ∈ M ^ n) : x ∈ M ^ n := by
  have : M.IsTwoSided := ⟨fun r hx => h.two _ hx r⟩
  induction n with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    obtain ⟨r, hr⟩ := exists_mul_sub_one_mem hM hs
    have hxn := ih (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
    have hmul := Ideal.mul_mem_mul hr hxn
    have he : x = r * (s * x) + (1 - r * s) * x := by noncomm_ring
    rw [he, Ideal.IsTwoSided.pow_succ]
    exact add_mem (by rw [← Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_left _ r hx) hmul

theorem right_pow_cancel (hM : M.IsMaximal) {s : R} (hs : s ∉ M) {x : R}
    (n : ℕ) (hx : x * s ∈ M ^ n) : x ∈ M ^ n := by
  have : M.IsTwoSided := ⟨fun r hx => h.two _ hx r⟩
  induction n with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    obtain ⟨r, hr⟩ := exists_mul_sub_one_mem hM hs
    have hr' : 1 - s * r ∈ M := (mem_or_mem h (show (1 - s * r) * s ∈ M by
      rw [show (1 - s * r) * s = s * (1 - r * s) by noncomm_ring]
      exact M.mul_mem_left s hr)).resolve_right hs
    have hxn := ih (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
    have hmul := Ideal.mul_mem_mul hxn hr'
    have he : x = (x * s) * r + x * (1 - s * r) := by noncomm_ring
    rw [he, Submodule.pow_succ]
    exact add_mem (by rw [← Submodule.pow_succ]; exact Ideal.mul_mem_right r _ hx) hmul

theorem saturate_pow (hM : M.IsMaximal) (n : ℕ) : saturate h (M ^ n) = M ^ n :=
  le_antisymm (fun _ ⟨_, hs, hx⟩ => left_pow_cancel h hM hs n hx) (le_saturate _ _)

theorem cross_maximal (a : R) (ha : a ∈ M) (s : R) (hs : s ∉ M) :
    ∃ t ∉ M, ∃ b ∈ M, t * a = b * s := by
  obtain ⟨t, b, ht, he⟩ := h.ore a s hs
  exact ⟨t, ht, b, (mem_or_mem h (he ▸ M.mul_mem_left t ha)).resolve_right hs, he⟩

theorem le_saturate_span (hM : M.IsMaximal) {π : R} (hπ : π ∉ M ^ 2) :
    M ≤ saturate h (Ideal.span {π}) := by
  intro x hx
  obtain ⟨s, hs, ⟨r, he⟩ | ⟨r, he⟩⟩ := h.comp x π
  · exact ⟨s, hs, Ideal.mem_span_singleton'.mpr ⟨r, he.symm⟩⟩
  · have hr : r ∉ M := by
      intro hr
      apply hπ
      apply left_pow_cancel h hM hs 2
      rw [he]
      rw [show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mem_mul hr hx
    exact ⟨r, hr, Ideal.mem_span_singleton'.mpr ⟨s, he⟩⟩

theorem pow_eq_saturate_span (hM : M.IsMaximal) {π : R} (hπ : π ∈ M)
    (hπ₂ : π ∉ M ^ 2) (n : ℕ) : M ^ n = saturate h (Ideal.span {π ^ n}) := by
  have : M.IsTwoSided := ⟨fun r hx => h.two _ hx r⟩
  apply le_antisymm
  · induction n with
    | zero => simp [Submodule.pow_zero, Ideal.span_singleton_one, saturate_eq_top h
        (show ¬ (⊤ : Ideal R) ≤ M from fun le => h.one (le Submodule.mem_top))]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ]
      apply (mul_le_saturate_of_right h (cross_maximal h) ih).trans
      apply le_of_saturate_le
      apply Ideal.mul_le.mpr
      intro a ha z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨s, hs, hsa⟩ := le_saturate_span h hM hπ₂ (h.two a ha r)
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hsa
      refine ⟨s, hs, Ideal.mem_span_singleton'.mpr ⟨v, ?_⟩⟩
      rw [pow_succ', ← mul_assoc v, hv, mul_assoc]
      simp only [mul_assoc]
  · rw [← saturate_pow h hM n]
    apply saturate_mono
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hπ n

/-- Elements of finite order multiply to the sum of their orders, provided the target
layer is nonzero. -/
theorem mul_not_mem_pow_succ (hM : M.IsMaximal) {π a b : R} (hπ : π ∈ M)
    (hπ₂ : π ∉ M ^ 2) {i j : ℕ} (ha : a ∈ M ^ i) (ha' : a ∉ M ^ (i + 1))
    (hb : b ∈ M ^ j) (hb' : b ∉ M ^ (j + 1))
    (hlayer : M ^ (i + j) ≠ M ^ (i + j + 1)) :
    a * b ∉ M ^ (i + j + 1) := by
  have : M.IsTwoSided := ⟨fun r hx => h.two _ hx r⟩
  rw [pow_eq_saturate_span h hM hπ hπ₂] at hb
  obtain ⟨t, ht, htb⟩ := hb
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp htb
  have hvM : v ∉ M := by
    intro hvm
    apply hb' (left_pow_cancel h hM ht _ ?_)
    rw [← hv, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul hvm (Ideal.pow_mem_pow hπ j)
  obtain ⟨s, a', hs, hsa⟩ := h.ore a t ht
  have ha'v : a' * v ∈ M ^ i := by
    apply Ideal.mul_mem_right
    apply right_pow_cancel h hM ht
    rw [← hsa]
    exact Ideal.mul_mem_left _ s ha
  have ha'v' : a' * v ∉ M ^ (i + 1) := by
    intro he
    apply ha' (left_pow_cancel h hM hs _ ?_)
    rw [hsa]
    exact Ideal.mul_mem_right t _ (right_pow_cancel h hM hvM _ he)
  rw [pow_eq_saturate_span h hM hπ hπ₂] at ha'v
  obtain ⟨u, hu, he⟩ := ha'v
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp he
  have hwM : w ∉ M := by
    intro hwm
    apply ha'v' (left_pow_cancel h hM hu _ ?_)
    rw [← hw, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul hwm (Ideal.pow_mem_pow hπ i)
  have heq : (u * s) * (a * b) = w * π ^ (i + j) := by
    calc
      _ = u * ((s * a) * b) := by simp only [mul_assoc]
      _ = u * ((a' * t) * b) := by rw [hsa]
      _ = (u * (a' * v)) * π ^ j := by simp only [mul_assoc, ← hv]
      _ = _ := by rw [← hw, mul_assoc, ← pow_add]
  intro hab
  have hpow : π ^ (i + j) ∈ M ^ (i + j + 1) := by
    apply left_pow_cancel h hM hwM
    rw [← heq]
    exact Ideal.mul_mem_left _ _ hab
  apply hlayer (le_antisymm ?_ (Ideal.pow_le_pow_right (Nat.le_succ _)))
  conv_lhs => rw [pow_eq_saturate_span h hM hπ hπ₂]
  rw [← saturate_pow h hM (i + j + 1)]
  exact saturate_mono h (Ideal.span_le.mpr (by simpa using hpow))

omit h in
theorem exists_order {x : R} {n : ℕ} (hx : x ∉ M ^ n) :
    ∃ i < n, x ∈ M ^ i ∧ x ∉ M ^ (i + 1) := by
  induction n with
  | zero => simp [Submodule.pow_zero] at hx
  | succ n ih =>
    by_cases hxn : x ∈ M ^ n
    · exact ⟨n, Nat.lt_succ_self n, hxn, hx⟩
    · obtain ⟨i, hi, hxi, hxi'⟩ := ih hxn
      exact ⟨i, hi.trans (Nat.lt_succ_self n), hxi, hxi'⟩

omit h in
/-- The powers remain fixed after the first equality of consecutive powers. -/
theorem eq_pow_of_stabilizes {e n : ℕ} (he : M ^ e = M ^ (e + 1)) (hen : e ≤ n) :
    M ^ n = M ^ e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hen
  clear hen
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show e + (k + 1) = (e + k) + 1 by omega, Submodule.pow_succ, ih, ← Submodule.pow_succ, ← he]

/-- If the filtration at a maximal ideal never stabilizes, its intersection is completely prime. -/
theorem isPrime_iInf_pow (hM : M.IsMaximal) {π : R} (hπ : π ∈ M)
    (hπ₂ : π ∉ M ^ 2) (hstrict : ∀ n : ℕ, M ^ n ≠ M ^ (n + 1)) :
    (⨅ n : ℕ, M ^ n).IsPrime := by
  refine ⟨fun htop => hM.ne_top (top_le_iff.mp ?_), fun {a b} hab => ?_⟩
  · rw [← htop]
    simpa only [Submodule.pow_one] using (iInf_le (fun n : ℕ => M ^ n) 1)
  · by_contra! hcon
    have hex : ∀ x : R, x ∉ (⨅ n : ℕ, M ^ n) → ∃ n : ℕ, x ∉ M ^ n := by
      intro x hx
      simpa only [Submodule.mem_iInf, not_forall] using hx
    obtain ⟨i, hi⟩ := hex a hcon.1
    obtain ⟨j, hj⟩ := hex b hcon.2
    obtain ⟨i, -, hai, hai'⟩ := exists_order (M := M) hi
    obtain ⟨j, -, hbj, hbj'⟩ := exists_order (M := M) hj
    exact mul_not_mem_pow_succ h hM hπ hπ₂ hai hai' hbj hbj' (hstrict (i + j))
      ((Submodule.mem_iInf _).mp hab _)

/-- Membership of triple products in the first stabilized power is symmetric. -/
theorem swap_of_mem_stable_pow (hM : M.IsMaximal) {π : R} (hπ : π ∈ M)
    (hπ₂ : π ∉ M ^ 2) {e : ℕ} (hstrict : ∀ n < e, M ^ n ≠ M ^ (n + 1))
    {a b c : R} (habc : a * b * c ∈ M ^ e) : a * c * b ∈ M ^ e := by
  have : M.IsTwoSided := ⟨fun r hx => h.two _ hx r⟩
  by_contra hn
  have ha : a ∉ M ^ e := fun ha => hn (Ideal.mul_mem_right b _ (Ideal.mul_mem_right c _ ha))
  have hb : b ∉ M ^ e := fun hb => hn (Ideal.mul_mem_left _ _ hb)
  have hc : c ∉ M ^ e := fun hc => hn (Ideal.mul_mem_right b _ (Ideal.mul_mem_left _ _ hc))
  obtain ⟨i, -, hi, hi'⟩ := exists_order ha
  obtain ⟨j, -, hj, hj'⟩ := exists_order hb
  obtain ⟨k, -, hk, hk'⟩ := exists_order hc
  have hsum : i + j + k < e := by
    by_contra! hle
    apply hn (Ideal.pow_le_pow_right (show e ≤ i + k + j by omega) ?_)
    rw [Ideal.IsTwoSided.pow_add, Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hi hk) hj
  have hab : a * b ∈ M ^ (i + j) := by
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hi hj
  have hab' := mul_not_mem_pow_succ h hM hπ hπ₂ hi hi' hj hj' (hstrict (i + j) (by omega))
  exact mul_not_mem_pow_succ h hM hπ hπ₂ hab hab' hk hk' (hstrict _ hsum)
    (Ideal.pow_le_pow_right (by omega) habc)

end DartLean.DistributiveSemiNoetherian


namespace DartLean.DistributiveSemiNoetherian

open DistributiveArmendariz

variable {R : Type u} [Ring R]

/-- The intersection of completely prime two-sided ideals. -/
def cpIntersection (R : Type u) [Ring R] : Ideal R :=
  ⨅ P : {P : Ideal R // P.IsTwoSided ∧ P.IsPrime}, (P : Ideal R)

theorem mem_cpIntersection {x : R} :
    x ∈ cpIntersection R ↔ ∀ P : Ideal R, P.IsTwoSided → P.IsPrime → x ∈ P := by
  simp only [cpIntersection, Submodule.mem_iInf, Subtype.forall, and_imp]

instance cpIntersection_twoSided : (cpIntersection R).IsTwoSided :=
  ⟨fun r hx => mem_cpIntersection.mpr fun P ht hp => by
    have := ht
    exact Ideal.mul_mem_right r P (mem_cpIntersection.mp hx P ht hp)⟩

theorem swap_cpIntersection {a b c : R} (h : a * b * c ∈ cpIntersection R) :
    a * c * b ∈ cpIntersection R := by
  refine mem_cpIntersection.mpr fun P htwo hp => ?_
  have := htwo
  rcases hp.mem_or_mem (mem_cpIntersection.mp h P htwo hp) with hab | hc
  · rcases hp.mem_or_mem hab with ha | hb
    · exact Ideal.mul_mem_right b P (Ideal.mul_mem_right c P ha)
    · exact Ideal.mul_mem_left P _ hb
  · exact Ideal.mul_mem_right b P (Ideal.mul_mem_left P a hc)

theorem reversible_cpIntersection {x y : R} (h : x * y ∈ cpIntersection R) :
    y * x ∈ cpIntersection R := by
  simpa using swap_cpIntersection (a := 1) (b := x) (c := y) (by simpa using h)

variable {M : Ideal R}

theorem cpIntersection_le_maximal (h : SatData M) (hM : M.IsMaximal) :
    cpIntersection R ≤ M :=
  fun _ hx => mem_cpIntersection.mp hx M ⟨fun r hx => h.two _ hx r⟩
    ⟨hM.ne_top, fun hab => mem_or_mem h hab⟩

/-- The saturation of the completely prime intersection is completely prime. -/
theorem isPrime_saturate_cpIntersection (h : SatData M) (hM : M.IsMaximal) :
    (saturate h (cpIntersection R)).IsPrime := by
  set C := cpIntersection R
  set P := saturate h C
  have hPM := saturate_le_maximal h (cpIntersection_le_maximal h hM)
  refine ⟨fun ht => hM.ne_top (top_le_iff.mp (ht ▸ hPM)), ?_⟩
  have hsq : ∀ {x : R}, x * x ∈ P → x ∈ P := by
    rintro x ⟨s, hs, hsxx⟩
    refine ⟨s, hs, mem_cpIntersection.mpr fun Q ht hQ => ?_⟩
    have he : s * x * x ∈ Q := by
      simpa only [mul_assoc] using mem_cpIntersection.mp hsxx Q ht hQ
    rcases hQ.mem_or_mem he with hsx | hx
    · exact hsx
    · exact Q.mul_mem_left s hx
  have hmid : ∀ {a c : R}, a * c ∈ P → ∀ b : R, a * b * c ∈ P := by
    rintro a c ⟨s, hs, hsac⟩ b
    refine ⟨s, hs, mem_cpIntersection.mpr fun Q ht hQ => ?_⟩
    have := ht
    rw [← mul_assoc, ← mul_assoc]
    have hsac' : s * a * c ∈ Q := by
      simpa only [mul_assoc] using mem_cpIntersection.mp hsac Q ht hQ
    rcases hQ.mem_or_mem hsac' with hsa | hc
    · exact Ideal.mul_mem_right c Q (Ideal.mul_mem_right b Q hsa)
    · exact Q.mul_mem_left _ hc
  have hrev : ∀ {a b : R}, a * b ∈ P → b * a ∈ P := by
    intro a b hab
    apply hsq
    simpa only [mul_assoc] using P.mul_mem_left b (Ideal.mul_mem_right a P hab)
  intro a b hab
  obtain ⟨s, hs, ⟨r, hr⟩ | ⟨r, hr⟩⟩ := h.comp a b
  · left
    apply saturate_of_mul_mem hs
    apply hsq
    have hh := P.mul_mem_left s (hmid hab r)
    nth_rw 2 [hr]
    simpa only [mul_assoc] using hh
  · right
    apply saturate_of_mul_mem hs
    apply hsq
    have hh := P.mul_mem_left s (hmid (hrev hab) r)
    nth_rw 2 [hr]
    simpa only [mul_assoc] using hh

/-- Membership of triple products in such an ideal is invariant under symmetry. -/
def IsSymmetric (I : Ideal R) : Prop :=
  ∀ a b c : R, a * b * c ∈ I → a * c * b ∈ I

/-- The least two-sided ideal with symmetric quotient. -/
def symmetryKernel (R : Type u) [Ring R] : Ideal R :=
  ⨅ I : {I : Ideal R // I.IsTwoSided ∧ IsSymmetric I}, (I : Ideal R)

theorem symmetryKernel_le {I : Ideal R} [I.IsTwoSided] (hI : IsSymmetric I) :
    symmetryKernel R ≤ I := by
  unfold symmetryKernel
  exact iInf_le (fun J : {J : Ideal R // J.IsTwoSided ∧ IsSymmetric J} => J.val)
    ⟨I, inferInstance, hI⟩

instance symmetryKernel_twoSided : (symmetryKernel R).IsTwoSided :=
  ⟨fun r hx => (Submodule.mem_iInf _).mpr fun ⟨I, ht, hI⟩ => by
    have := ht
    exact Ideal.mul_mem_right r I (symmetryKernel_le hI hx)⟩

theorem symmetryKernel_symm : IsSymmetric (symmetryKernel R) := by
  intro a b c hx
  refine (Submodule.mem_iInf _).mpr fun ⟨I, ht, hI⟩ => ?_
  exact hI a b c ((Submodule.mem_iInf _).mp hx ⟨I, ht, hI⟩)

theorem symmetryKernel_reversible {x y : R} (h : x * y ∈ symmetryKernel R) :
    y * x ∈ symmetryKernel R := by
  simpa using symmetryKernel_symm 1 x y (by simpa using h)

theorem symmetryKernel_le_cpIntersection : symmetryKernel R ≤ cpIntersection R :=
  symmetryKernel_le fun _ _ _ => swap_cpIntersection

theorem symmetric_quotient_symmetryKernel : P_36 (R ⧸ symmetryKernel R) := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h
  change Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b * Ideal.Quotient.mk _ c = 0 at h
  change Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ b = 0
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  exact symmetryKernel_symm a b c h

/-- Every element of the completely prime intersection is nilpotent modulo the symmetry kernel. -/
theorem exists_pow_mem_symmetryKernel {a : R} (ha : a ∈ cpIntersection R) :
    ∃ n : ℕ, a ^ n ∈ symmetryKernel R := by
  let I := symmetryKernel R
  let f := Ideal.Quotient.mk I
  by_contra! h
  obtain ⟨Q, hQ, hav⟩ := SymDistACCP.exists_isCP_avoid
    (symmetric_quotient_symmetryKernel (R := R)) {1} (by simp)
    (fun s hs t ht => by simp_all) (f a) (by
      intro s hs n
      simp only [Set.mem_singleton_iff] at hs
      subst s
      intro hzero
      apply h n
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [one_mul, ← map_pow] using hzero)
  let P : Ideal R := {
    carrier := f ⁻¹' Q
    zero_mem' := by simpa [f] using hQ.zero_mem
    add_mem' {x y} hx hy := by
      change f (x + y) ∈ Q
      exact (map_add f x y).symm ▸ hQ.add_mem hx hy
    smul_mem' r x hx := by
      change f (r * x) ∈ Q
      exact (map_mul f r x).symm ▸ hQ.mul_left (f r) hx }
  have ht : P.IsTwoSided := ⟨fun {x} r hx => by
    change f (x * r) ∈ Q
    exact (map_mul f x r).symm ▸ hQ.mul_right (f r) hx⟩
  have hp : P.IsPrime := ⟨fun htop => hQ.one_not_mem (by
    have h1 : (1 : R) ∈ P := htop ▸ Submodule.mem_top
    simpa [f] using (show f 1 ∈ Q from h1)), fun {x y} hxy => by
      change f (x * y) ∈ Q at hxy
      rw [map_mul] at hxy
      exact hQ.mem_or_mem hxy⟩
  exact hav 1 (by simp) 1 (by simpa using (show f a ∈ Q from mem_cpIntersection.mp ha P ht hp))

/-- The interleaved product and the collected product have the same factors. -/
private theorem perm_interleaved {S : Type*} (a b : S) (n : ℕ) :
    ((List.replicate n [a, b]).flatten).Perm (List.replicate n a ++ List.replicate n b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    exact (ih.cons b |>.cons a).trans ((List.perm_middle).symm.cons a)

theorem collected_pow_mem_symmetryKernel {s a : R} {n : ℕ}
    (h : (s * a) ^ n ∈ symmetryKernel R) : s ^ n * a ^ n ∈ symmetryKernel R := by
  let f := Ideal.Quotient.mk (symmetryKernel R)
  have heq : ∀ n : ℕ, (List.replicate n [f s, f a]).flatten.prod = (f s * f a) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.prod_append, ih, pow_succ']
      simp
  have hz : (List.replicate n [f s, f a]).flatten.prod = 0 := by
    rw [heq, ← map_mul, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  have hz' := SymmetricProd.prod_eq_zero_of_perm symmetric_quotient_symmetryKernel
    (perm_interleaved (f s) (f a) n) hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [List.prod_append, List.prod_replicate, ← map_pow, ← map_mul] using hz'

end DartLean.DistributiveSemiNoetherian
