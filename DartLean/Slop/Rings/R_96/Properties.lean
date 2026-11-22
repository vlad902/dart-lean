module

public import DartLean.Slop.Rings.R_96.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.CommutativeAlgebra.PrimeQuotientCover
public import DartLean.Slop.Rings.R_96.PrimeCases
public import DartLean.Slop.CommutativeAlgebra.IntJacobson
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.RingProperties.P_139.Meta
public import DartLean.Slop.Rings.R_96.Subsets
public import DartLean.Slop.Radicals.JacobsonBotProperties
public import DartLean.Slop.RingTheorems.T_130
public import DartLean.RingProperties.P_67.Def

@[expose] public section

/-! # `R_96`: ring-property facts

Proofs of `P_m` facts about `R_96` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_96 : P_1 R_96 := by
  dsimp [P_1]
  infer_instance

end

section

/-- **`PROP_000048` (`I₀`) holds for `RING_000096`.**  `R(ℚ, ℤ)` has zero Jacobson radical, and a
nonzero ideal contains a nonzero coordinate idempotent: rescale a nonzero coordinate of any
nonzero element (`P_48_EvConst`). -/
@[dart_ring_property]
theorem P_48_R_96 : P_48 R_96 := P_48_EvConst S_96

end

section

/-- `R_96 = R(ℚ, ℤ)` is Zorn: I_0 (`P_48_R_96`) with nil (zero) radical (`T_130`). -/
@[dart_ring_property]
theorem P_49_R_96 : P_49 R_96 := T_130.mpr ⟨P_48_R_96, P_22_of_jacobson_eq_bot R_96_jacobson_eq⟩

end

section

/-! ### `RING_000096 = R(ℚ, ℤ)` is Bézout (`PROP_000067`)

For a field `D` and a Bézout subring `S`, `R(D, S)` is Bézout.
Given `a, b`, constant from `N` on with values `α, β ∈ S`, write `(α, β) = (d)` in `S`, with
`α = dα'`, `β = dβ'`, `d = uα + vβ`, and put

* `g(k) = 0` or `1` for `k < N` (`1` iff `a(k) ≠ 0` or `b(k) ≠ 0`), `g(k) = d` for `k ≥ N`;
* `r = (a(k)⁻¹ | u)`, `s = ([a(k) = 0] b(k)⁻¹ | v)`, so `ra + sb = g`;
* `hₐ = (a(k) | α')`, `h_b = (b(k) | β')`, so `a = hₐ g`, `b = h_b g`.

Hence `(a, b) = (g)`. -/

section General

variable {D : Type*} [Field D] (S : Subring D)

/-- An eventually-constant sequence with prescribed values below `N` and value `c ∈ S` from
`N` on. -/
def EvConst.glue (N : ℕ) (f : ℕ → D) (c : S) : EvConst S :=
  ⟨fun k => if k < N then f k else c, ⟨c, c.property, N, fun k hk => by simp [not_lt.mpr hk]⟩⟩

theorem EvConst.glue_apply (N : ℕ) (f : ℕ → D) (c : S) (k : ℕ) :
    ((EvConst.glue S N f c : EvConst S) : ℕ → D) k = if k < N then f k else c := rfl

/-- **`R(D, S)` is Bézout when `S` is.** -/
theorem isBezout_evConst [IsBezout S] : IsBezout (EvConst S) := by
  classical
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  obtain ⟨α, hα, Na, hNa⟩ := mem_EvConst.mp a.property
  obtain ⟨β, hβ, Nb, hNb⟩ := mem_EvConst.mp b.property
  set N := max Na Nb
  have ha : ∀ k ≥ N, (a : ℕ → D) k = α := fun k hk => hNa k (le_trans (le_max_left _ _) hk)
  have hb : ∀ k ≥ N, (b : ℕ → D) k = β := fun k hk => hNb k (le_trans (le_max_right _ _) hk)
  -- the gcd in `S`
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {(⟨α, hα⟩ : S), ⟨β, hβ⟩})
    ⟨{⟨α, hα⟩, ⟨β, hβ⟩}, by simp⟩).principal
  have hdmem : d ∈ (Ideal.span {(⟨α, hα⟩ : S), ⟨β, hβ⟩} : Ideal S) := by
    rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hdmem
  have hαd : (⟨α, hα⟩ : S) ∈ (Submodule.span S {d} : Ideal S) := by
    rw [← hd]; exact Ideal.subset_span (by simp)
  have hβd : (⟨β, hβ⟩ : S) ∈ (Submodule.span S {d} : Ideal S) := by
    rw [← hd]; exact Ideal.subset_span (by simp)
  obtain ⟨α', hα'⟩ := Ideal.mem_span_singleton'.mp hαd
  obtain ⟨β', hβ'⟩ := Ideal.mem_span_singleton'.mp hβd
  have hα'D : (α' : D) * d = α := congrArg Subtype.val hα'
  have hβ'D : (β' : D) * d = β := congrArg Subtype.val hβ'
  have huvD : (u : D) * α + (v : D) * β = d := congrArg Subtype.val huv
  -- the generator and the coefficients
  let g := EvConst.glue S N (fun k => if (a : ℕ → D) k = 0 ∧ (b : ℕ → D) k = 0 then 0 else 1) d
  let r := EvConst.glue S N (fun k => ((a : ℕ → D) k)⁻¹) u
  let s := EvConst.glue S N
    (fun k => if (a : ℕ → D) k = 0 then ((b : ℕ → D) k)⁻¹ else 0) v
  let ka := EvConst.glue S N (fun k => (a : ℕ → D) k) α'
  let kb := EvConst.glue S N (fun k => (b : ℕ → D) k) β'
  have hg : r * a + s * b = g := by
    apply Subtype.ext; funext k
    change (r : ℕ → D) k * (a : ℕ → D) k + (s : ℕ → D) k * (b : ℕ → D) k = (g : ℕ → D) k
    simp only [r, s, g, EvConst.glue_apply]
    by_cases hk : k < N
    · simp only [hk, ite_true]
      by_cases ha0 : (a : ℕ → D) k = 0
      · by_cases hb0 : (b : ℕ → D) k = 0
        · simp [ha0, hb0]
        · simp [ha0, hb0]
      · simp [ha0]
    · simp only [hk, ite_false]
      rw [ha k (not_lt.mp hk), hb k (not_lt.mp hk)]
      exact huvD
  have hka : ka * g = a := by
    apply Subtype.ext; funext k
    change (ka : ℕ → D) k * (g : ℕ → D) k = (a : ℕ → D) k
    simp only [ka, g, EvConst.glue_apply]
    by_cases hk : k < N
    · simp only [hk, ite_true]
      split_ifs with h0
      · simp [h0.1]
      · simp
    · simp only [hk, ite_false]
      rw [ha k (not_lt.mp hk)]
      exact hα'D
  have hkb : kb * g = b := by
    apply Subtype.ext; funext k
    change (kb : ℕ → D) k * (g : ℕ → D) k = (b : ℕ → D) k
    simp only [kb, g, EvConst.glue_apply]
    by_cases hk : k < N
    · simp only [hk, ite_true]
      split_ifs with h0
      · simp [h0.2]
      · simp
    · simp only [hk, ite_false]
      rw [hb k (not_lt.mp hk)]
      exact hβ'D
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton'.mpr ⟨ka, hka⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨kb, hkb⟩
  · change Ideal.span {g} ≤ _
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_pair.mpr ⟨r, s, hg⟩

end General

/-- `S_96 ≅ ℤ` is Bézout. -/
theorem isBezout_S_96 : IsBezout S_96 := intToS96_surjective.isBezout intToS96

/-- `RING_000096` is Bézout. -/
theorem R_96_isBezout : IsBezout R_96 := by
  have := isBezout_S_96
  exact isBezout_evConst S_96

/-- `RING_000096` **has** `PROP_000067` (Bézout), left cell. -/
@[dart_ring_property]
theorem P_67_left_R_96 : P_67.left R_96 := R_96_isBezout

/-- `RING_000096` **has** `PROP_000067` (Bézout), right cell (`R_96` is commutative). -/
@[dart_ring_property]
theorem P_67_right_R_96 : P_67.right R_96 := by
  have hcomm : IsMulCommutative R_96 := ⟨⟨mul_comm⟩⟩
  exact RingProperty.right_of_isMulCommutative hcomm P_67_left_R_96

end

section

/-! ### `RING_000096` has essential socle (`PROP_000101`)

With `e_k = (0, …, 1, …, 0) ∈ V ⊆ R_96`, the ideal `e_k R = ℚ e_k` is minimal: a nonzero element
`f e_k = f(k) e_k` of it gives back `e_k = (f(k)⁻¹ e_k) · (f e_k)`.  A nonzero `x ∈ R_96` has some
`x k ≠ 0`, and then `e_k x = x(k) e_k ∈ soc(R_96)`.  The ring is commutative, so the right-handed
statement transports from the left one. -/

namespace R_96

/-- `q · e_k`, as an element of `R_96`. -/
def single (k : ℕ) (q : ℚ) : R_96 :=
  ⟨(Pi.single k q : ℕ → ℚ), evZero_subset_EvConst ⟨k + 1, fun i hi => by
    rw [Pi.single_apply, ite_eq_right_iff]
    intro h
    omega⟩⟩

theorem single_mul (k : ℕ) (q : ℚ) (x : R_96) : single k q * x = single k (q * x.val k) := by
  refine Subtype.ext (funext fun i => ?_)
  change (Pi.single k q : ℕ → ℚ) i * x.val i = (Pi.single k (q * x.val k) : ℕ → ℚ) i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

theorem single_ne_zero (k : ℕ) {q : ℚ} (hq : q ≠ 0) : single k q ≠ 0 := by
  intro h
  have := congrFun (congrArg Subtype.val h) k
  exact hq (by simpa [single] using this)

theorem apply_single_ne (k : ℕ) (q : ℚ) {j : ℕ} (h : j ≠ k) : (single k q).val j = 0 := by
  simp [single, h]

theorem isAtom_span (k : ℕ) : IsAtom (Ideal.span {single k 1} : Ideal R_96) := by
  refine ⟨fun h => ?_, fun J hJ => ?_⟩
  · have : single k 1 ∈ (⊥ : Ideal R_96) := h ▸ Ideal.mem_span_singleton_self _
    exact single_ne_zero k one_ne_zero (by simpa using this)
  · by_contra hne
    obtain ⟨x, hxJ, hx0⟩ := (Submodule.ne_bot_iff J).1 hne
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hJ.le hxJ)
    have hxk : x.val k ≠ 0 := by
      intro h0
      apply hx0
      refine Subtype.ext (funext fun j => ?_)
      by_cases hj : j = k
      · subst hj; exact h0
      · rw [← hc]
        change c.val j * (single k 1).val j = 0
        rw [apply_single_ne k 1 hj, mul_zero]
    have h1 : single k (x.val k)⁻¹ * x = single k 1 := by
      rw [single_mul, inv_mul_cancel₀ hxk]
    have : single k 1 ∈ J := h1 ▸ Ideal.mul_mem_left J _ hxJ
    exact hJ.not_ge ((Ideal.span_le).2 (Set.singleton_subset_iff.2 this))

end R_96

@[dart_ring_property]
theorem P_101_left_R_96 : P_101.left R_96 := by
  intro K hK hcon
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨k, hk⟩ : ∃ k, x.val k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Subtype.ext (funext h))
  have h1 : R_96.single k 1 * x = R_96.single k (x.val k) := by
    rw [R_96.single_mul, one_mul]
  have hK' : R_96.single k (x.val k) ∈ K := h1 ▸ Ideal.mul_mem_left K _ hxK
  have hS : R_96.single k (x.val k) ∈ Ring.socle R_96 := by
    rw [socle_eq_sSup_atoms]
    refine (le_sSup (show Ideal.span {R_96.single k 1} ∈ {p : Ideal R_96 | IsAtom p} from
      R_96.isAtom_span k)) ?_
    refine Ideal.mem_span_singleton'.2 ⟨R_96.single k (x.val k), ?_⟩
    have h11 : (R_96.single k 1).val k = 1 := by simp [R_96.single]
    rw [R_96.single_mul, h11, mul_one]
  have hmem : R_96.single k (x.val k) ∈ Ring.socle R_96 ⊓ K := ⟨hS, hK'⟩
  rw [hcon] at hmem
  exact R_96.single_ne_zero k hk (by simpa using hmem)

@[dart_ring_property]
theorem P_101_right_R_96 : P_101.right R_96 :=
  (RingProperty.left_iff_right_of_isMulCommutative (P := P_101) (R := R_96) inferInstance).mp
    P_101_left_R_96

end

section

/-- **`RING_000096 = R(ℚ, ℤ)` is a Jacobson ring** (`PROP_000125`).  Every prime contains the
kernel of a coordinate evaluation onto the field `ℚ`, or the kernel of the tail map onto `ℤ`
(`R_96.ker_le_of_isPrime`); both quotients are Jacobson
(`isJacobsonRing_of_forall_isPrime_exists_quotient`). -/
@[dart_ring_property]
theorem P_125_R_96 : P_125 R_96 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change IsJacobsonRing (EvConst S_96)
  refine isJacobsonRing_of_forall_isPrime_exists_quotient fun P hP => ?_
  rcases R_96.ker_le_of_isPrime S_96 P with ⟨i, hi⟩ | h
  · exact ⟨_, hi, isJacobsonRing_quotient_ker _ (EvConst.eval_surjective S_96 i)⟩
  · have : IsJacobsonRing S_96 := isJacobsonRing_of_surjective ⟨intToS96, intToS96_surjective⟩
    exact ⟨_, h, isJacobsonRing_quotient_ker _ (EvConst.tail_surjective S_96)⟩

end

section

/-- **`RING_000096 = R(ℚ, ℤ)` is universally Japanese** (`PROP_000139`), "UJmin": every prime
contains the kernel of a coordinate evaluation onto `ℚ` or of the tail map onto `ℤ`
(`R_96.ker_le_of_isPrime`), and `ℚ`, `ℤ` are universally Japanese
(`P_139_of_forall_isPrime_exists_quotient`). -/
@[dart_ring_property]
theorem P_139_R_96 : P_139 R_96 := by
  refine P_139_of_forall_isPrime_exists_quotient fun P hP => ?_
  rcases R_96.ker_le_of_isPrime S_96 P with ⟨i, hi⟩ | h
  · exact ⟨_, hi, P_139_quotient_ker _ (EvConst.eval_surjective S_96 i) (P_139_of_field ℚ)⟩
  · exact ⟨_, h, P_139_quotient_ker _ (EvConst.tail_surjective S_96)
      (P_139_of_surjective intToS96 intToS96_surjective (P_139_of_finiteType_int ℤ inferInstance))⟩

end

section

/-- `R_96 = R(ℚ, ℤ)` is potent: I_0 (`P_48_R_96`), and idempotents lift trivially since `J = 0`. -/
@[dart_ring_property]
theorem P_146_R_96 : P_146 R_96 := P_146_of_P_48_of_jacobson_eq_bot P_48_R_96 R_96_jacobson_eq

end

end DartLean
