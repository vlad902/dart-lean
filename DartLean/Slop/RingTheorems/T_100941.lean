module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingTheorems.T_160


@[expose] public section

universe u

namespace DartLean

/-! # `T_100941` — commutative ∧ FI-injective ∧ nilpotent radical ⟹ strongly π-regular

**No citation.**  The argument is original to this project.

**Proof.**  Let `R` be commutative and FI-injective with `J = J(R)`, `J^N = 0`.

0. FI ⟹ P-injective (`T_160`), so `ann(b) ⊆ ann(y)` gives `y ∈ bR` (`P_95_iff`), and an element
   with essential annihilator lies in `J` (`mem_jacobson_of_isEssential_leftAnnihilator_pInjective`,
   Nicholson–Yousif Thm 5.14).
1. Fix `x`.  Take `K` maximal with `K ∩ xR = 0`, so `xR ⊕ K` is essential
   (`exists_disjoint_sup_essential`).  FI applied to the projection `xR ⊕ K → xR` gives `c` with
   `cx = x`, `cK = 0` (`FIInjective.exists_mul_of_disjoint`).  `c² - c` kills `xR ⊕ K`, so
   `c² - c ∈ J`, hence `c^m - c ∈ J` for all `m ≥ 1`.
2. If `a^m x = 0` (`m ≥ 1`), then `a^m c` kills `xR ⊕ K`, so `a^m c ∈ J`, and
   `(ac)^m = a^m c + a^m (c^m - c) ∈ J`.  Thus `ac` is nilpotent, so `ac ∈ J` and `(ac)^N = 0`.
   Then `a^N x = a^N c^N x = (ac)^N x = 0`.
3. With `n = N + 1`: `a^{n+1} y = 0 ⟹ a^N y = 0 ⟹ a^n y = 0`, so `ann(a^{n+1}) ⊆ ann(a^n)` and
   P-injectivity gives `a^n ∈ a^{n+1}R`. -/

namespace FINilpotentRadical

variable {R : Type u} [Ring R]

/-- A nilpotent element of a commutative ring lies in the Jacobson radical. -/
theorem mem_jacobson_of_isNilpotent (hcomm : ∀ x y : R, x * y = y * x) {z : R}
    (hz : IsNilpotent z) : z ∈ Ring.jacobson R :=
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.2 fun y =>
    (Commute.isNilpotent_mul_left (hcomm y z) hz).isUnit_one_add

/-- **Key claim (step 2).**  In a commutative left FI-injective ring with `J(R)^N = 0`,
`a^m x = 0` implies `a^N x = 0`. -/
theorem pow_mul_eq_zero (hcomm : ∀ x y : R, x * y = y * x) (h : P_108.left R) {N : ℕ}
    (hN : Ring.jacobson R ^ N = ⊥) (a x : R) {m : ℕ} (hm : 0 < m) (hx : a ^ m * x = 0) :
    a ^ N * x = 0 := by
  have hpi : P_95.left R := T_160 h
  have hJN : ∀ j ∈ Ring.jacobson R, j ^ N = 0 := fun j hj => by
    have := Ideal.pow_mem_pow hj N
    rwa [hN, Ideal.mem_bot] at this
  obtain ⟨K, hdisj, hess⟩ := exists_disjoint_sup_essential (Ideal.span {x} : Ideal R)
  obtain ⟨c, hK, hL⟩ := FIInjective.exists_mul_of_disjoint h hdisj.symm
    (Submodule.fg_span_singleton x)
  -- anything killing `Rx ⊔ K` on the right lies in `J`
  have hkill : ∀ z : R, (∀ y ∈ Ideal.span {x} ⊔ K, y * z = 0) → z ∈ Ring.jacobson R := by
    intro z hz
    refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi
      (IsEssential.mono (fun y hy => ?_) hess)
    exact mem_leftAnnihilator_singleton.mpr (hz y hy)
  have hxc : x * c = x := hL x (Ideal.subset_span rfl)
  have hc2 : c * c - c ∈ Ring.jacobson R := by
    refine hkill _ fun y hy => ?_
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
    have h1 := hL l hl
    have h2 := hK k hk
    calc (l + k) * (c * c - c) = (l * c) * c - l * c + ((k * c) * c - k * c) := by noncomm_ring
      _ = 0 := by rw [h1, h1, h2]; simp
  have hcm : ∀ m : ℕ, c ^ (m + 1) - c ∈ Ring.jacobson R := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : c ^ (m + 1 + 1) - c = c * (c ^ (m + 1) - c) + (c * c - c) := by
        rw [pow_succ' c (m + 1)]; noncomm_ring
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ ih) hc2
  have hamc : a ^ m * c ∈ Ring.jacobson R := by
    refine hkill _ fun y hy => ?_
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hl
    have h2 := hK k hk
    calc (r * x + k) * (a ^ m * c) = r * (x * a ^ m) * c + (k * a ^ m) * c := by noncomm_ring
      _ = r * (a ^ m * x) * c + a ^ m * (k * c) := by
          rw [hcomm x (a ^ m), hcomm k (a ^ m)]; noncomm_ring
      _ = 0 := by rw [hx, h2]; simp
  have hacm : (a * c) ^ m ∈ Ring.jacobson R := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hm
    rw [(show Commute a c from hcomm a c).mul_pow]
    have : a ^ (0 + m' + 1) * c ^ (0 + m' + 1) =
        a ^ (0 + m' + 1) * c + a ^ (0 + m' + 1) * (c ^ (m' + 1) - c) := by
      simp only [zero_add]; noncomm_ring
    rw [this]
    exact add_mem hamc (Ideal.mul_mem_left _ _ (hcm m'))
  have hac : a * c ∈ Ring.jacobson R :=
    mem_jacobson_of_isNilpotent hcomm ⟨m * N, by rw [pow_mul]; exact hJN _ hacm⟩
  have hxcN : ∀ n : ℕ, x * c ^ n = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hxc]
  calc a ^ N * x = a ^ N * (x * c ^ N) := by rw [hxcN]
    _ = (a * c) ^ N * x := by
        rw [(show Commute a c from hcomm a c).mul_pow, hcomm x (c ^ N), mul_assoc]
    _ = 0 := by rw [hJN _ hac, zero_mul]

/-- **Commutative ∧ left FI-injective ∧ nilpotent radical ⟹ strongly π-regular.** -/
theorem p45_of_comm_of_p108_left_of_p21 (hcomm : ∀ x y : R, x * y = y * x)
    (h : P_108.left R) (h21 : P_21 R) : P_45 R := by
  obtain ⟨N, hN⟩ := (h21 : IsNilpotent (Ring.jacobson R))
  have hN' : Ring.jacobson R ^ N = ⊥ := hN
  intro a
  obtain ⟨y, hy⟩ := (P_95_iff R).mp (T_160 h) (a ^ (N + 1 + 1)) (a ^ (N + 1)) fun z hz => by
    have h1 : a ^ (N + 1 + 1) * z = 0 := by rw [hcomm]; exact hz
    have h2 := pow_mul_eq_zero hcomm h hN' a z (Nat.succ_pos _) h1
    rw [hcomm, pow_succ', mul_assoc, h2, mul_zero]
  exact ⟨N + 1, y, Nat.succ_pos _, hy⟩

end FINilpotentRadical

variable {R : Type u} [Ring R]

/-- **T_100941** (side codes `0 ∧ 2 ∧ 0 ⟹ 0`): *commutative ∧ left FI-injective ∧ nilpotent radical ⟹
strongly π-regular*. -/
@[dart_ring_theorem]
theorem T_100941 : P_1 R ∧ P_108.left R ∧ P_21 R → P_45 R := fun ⟨hc, hfi, h21⟩ =>
  FINilpotentRadical.p45_of_comm_of_p108_left_of_p21 (fun x y => hc.is_comm.comm x y) hfi h21

/-- Mirror of `T_100941` (side codes `0 ∧ 3 ∧ 0 ⟹ 0`): for a commutative ring the two sides of
FI-injectivity coincide. -/
theorem T_100941_mirror : P_1 R ∧ P_108.right R ∧ P_21 R → P_45 R := fun ⟨hc, hfi, h21⟩ =>
  T_100941 ⟨hc, (RingProperty.left_iff_right_of_isMulCommutative hc).2 hfi, h21⟩

end DartLean
