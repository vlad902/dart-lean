module

public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_91.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Local left perfect right IN rings that are not right dual

Engine of `T_101258`–`T_101260`.  Everything is stated in `R` itself (no passage to `Rᵐᵒᵖ`), with
`J = J(R)`:

* `chain`: the left T-nilpotence of `J` (`P_82.left`, products `a₀ a₁ ⋯ aₙ` in index order) kills
  every infinite chain `P, P a₀, P a₀ a₁, …` of right multiplications by elements of `J`;
* `exists_deep`: for `x ≠ 0` some `x y ≠ 0` has `x y J = 0`;
* call `x` **bad** (`Bad`) if `x ≠ 0` and `R x ∩ l(J) = 0`;
* `exists_bad`: a local left perfect right IN ring that is not right dual has a bad element
  (a minimal `x ∈ r(l(T)) ∖ T`, in the sense `x J ⊆ T`, is bad);
* `jac_mul_eq_zero`: a bad `v` such that no `v r` (`r ∈ J`) is bad and nonzero has `J v = 0`
  (for `a ∈ J` with `a v ≠ 0`, the right IN condition on the pair `v r R`, `(v r + a v) R` gives
  `v J ⊆ a v J ⊆ aⁿ v J = 0`);
* `exists_witness`: so a local left perfect right IN ring that is not right dual has `w` with
  `J w = 0 ≠ w J`, i.e. `Soc(_R R) ⊄ Soc(R_R)`.
-/

namespace LocalPerfectIN

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R

/-! ### Left T-nilpotence -/

/-- **Chains of right multiplications terminate.**  If `X 1`, `¬ X 0`, and every `P` with `X P`
has some `j ∈ J` with `X (P * j)`, the left T-nilpotence of `J` is violated. -/
theorem chain (hT : P_82.left R) (X : R → Prop) (h1 : X 1)
    (hstep : ∀ P, X P → ∃ j ∈ J, X (P * j)) (h0 : ¬ X 0) : False := by
  classical
  choose g hgJ hg using hstep
  let s : ℕ → {P // X P} := fun n =>
    Nat.rec ⟨1, h1⟩ (fun _ p => ⟨p.val * g p.val p.property, hg p.val p.property⟩) n
  let f : ℕ → R := fun n => g (s n).val (s n).property
  have hs : ∀ n, (s n).val = (List.ofFn (fun i : Fin n => f i)).prod := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]
  obtain ⟨n, hn⟩ := hT.2 f (fun i => hgJ _ _)
  have e := (hs (n + 1)).trans hn
  have h := (s (n + 1)).property
  exact h0 (e ▸ h)

/-- In a left perfect ring every element of `J` is nilpotent. -/
theorem exists_pow_eq_zero (hT : P_82.left R) {a : R} (ha : a ∈ J) : ∃ n : ℕ, a ^ n = 0 := by
  obtain ⟨n, hn⟩ := hT.2 (fun _ => a) (fun _ => ha)
  refine ⟨n + 1, ?_⟩
  rw [← hn, List.ofFn_const, List.prod_replicate]

/-- **Deep elements.**  For `x ≠ 0` some `x y ≠ 0` has `x y J = 0`. -/
theorem exists_deep (hT : P_82.left R) {x : R} (hx : x ≠ 0) :
    ∃ y : R, x * y ≠ 0 ∧ ∀ j ∈ J, x * y * j = 0 := by
  by_contra h
  push Not at h
  refine chain hT (fun P => x * P ≠ 0) (by simpa using hx) (fun P hP => ?_) (by simp)
  obtain ⟨j, hj, hne⟩ := h P hP
  exact ⟨j, hj, by rwa [← mul_assoc]⟩

/-! ### Local rings -/

section Local

variable [IsLocalRing R]

theorem not_isUnit_of_mem {a : R} (ha : a ∈ J) : ¬ IsUnit a := fun hu =>
  (Ring.jacobson_lt_top (R := R)).ne ((Ideal.eq_top_iff_one _).2 (by
    obtain ⟨u, rfl⟩ := hu
    simpa using (Ring.jacobson R).mul_mem_left (↑u⁻¹ : R) ha))

/-- `l(x) ⊆ J` for `x ≠ 0`. -/
theorem mem_of_mul_eq_zero {a x : R} (hx : x ≠ 0) (h : a * x = 0) : a ∈ J := by
  rcases IsLocalRing.isUnit_or_mem_jacobson a with hu | hJ
  · exact absurd ((hu.mul_right_eq_zero).1 h) hx
  · exact hJ

end Local

/-! ### The right IN condition, elementwise in `R` -/

/-- `P_106.right` unfolded in `R`: right ideals are `Ideal Rᵐᵒᵖ`, read through `op`. -/
theorem in_right (h : P_106.right R) (B C : Ideal Rᵐᵒᵖ) (a : R)
    (ha : ∀ y : R, op y ∈ B → op y ∈ C → a * y = 0) :
    ∃ b c : R, (∀ y, op y ∈ B → b * y = 0) ∧ (∀ y, op y ∈ C → c * y = 0) ∧ a = b + c := by
  obtain ⟨b, c, hb, hc, hbc⟩ := (h B C (op a)).mp fun x hx => by
    have := ha x.unop (by simpa using hx.1) (by simpa using hx.2)
    rw [← op_unop x, ← op_mul, this, op_zero]
  refine ⟨b.unop, c.unop, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · have := hb (op y) hy
    apply op_injective
    rw [op_mul, op_unop, op_zero]
    exact this
  · have := hc (op y) hy
    apply op_injective
    rw [op_mul, op_unop, op_zero]
    exact this
  · rw [← unop_op a, hbc, unop_add]

theorem op_mem_span_iff {x y : R} : op x ∈ Ideal.span {op y} ↔ ∃ q : R, x = y * q := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.unop, op_injective (by rw [← hq, op_mul, op_unop])⟩
  · rintro ⟨q, rfl⟩
    exact ⟨op q, by rw [op_mul]⟩

/-- A sufficient condition for `P_91.right`, in `R`: every `x ∈ r(l(B))` lies in `B`. -/
theorem P_91_right_of (h : ∀ B : Ideal Rᵐᵒᵖ, ∀ x : R,
    (∀ y : R, (∀ b : R, op b ∈ B → y * b = 0) → y * x = 0) → op x ∈ B) : P_91.right R := by
  intro B
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  rw [← op_unop x]
  refine h B x.unop fun y hy => ?_
  have := hx (op y) fun b hb => by
    rw [← op_unop b, ← op_mul, hy b.unop (by simpa using hb), op_zero]
  rw [← op_unop x, ← op_mul] at this
  exact op_injective (by rw [this, op_zero])

/-! ### Bad elements -/

/-- `x` is **bad**: `x ≠ 0` and `R x ∩ l(J) = 0`. -/
def Bad (x : R) : Prop := x ≠ 0 ∧ ∀ a : R, (∀ j ∈ J, a * x * j = 0) → a * x = 0

theorem Bad.mul_left {v a : R} (hv : Bad v) (hav : a * v ≠ 0) : Bad (a * v) :=
  ⟨hav, fun b hb => by
    rw [← mul_assoc] at hb ⊢
    exact hv.2 _ hb⟩

/-- A bad element is not in `l(J)`. -/
theorem Bad.exists_mul_ne_zero {v : R} (hv : Bad v) : ∃ c ∈ J, v * c ≠ 0 := by
  by_contra h
  push Not at h
  exact hv.1 (by simpa using hv.2 1 (by simpa using h))

/-- A bad element `v` all of whose nonzero `v r` (`r ∈ J`) are not bad. -/
theorem exists_bad_min (hT : P_82.left R) {v₀ : R} (hv₀ : Bad v₀) :
    ∃ v : R, Bad v ∧ ∀ r ∈ J, v * r ≠ 0 → ¬ Bad (v * r) := by
  by_contra h
  push Not at h
  refine chain hT (fun P => Bad (v₀ * P)) (by simpa using hv₀) (fun P hP => ?_)
    (fun h0 => by simp [Bad] at h0)
  obtain ⟨r, hr, -, hbad⟩ := h _ hP
  exact ⟨r, hr, by rwa [← mul_assoc]⟩

variable [IsLocalRing R]

/-- **A local left perfect right IN ring that is not right dual has a bad element.** -/
theorem exists_bad (hT : P_82.left R) (hIN : P_106.right R) (hnd : ¬ P_91.right R) :
    ∃ x : R, Bad x := by
  classical
  by_contra hno
  push Not at hno
  apply hnd
  refine P_91_right_of fun B x hx => ?_
  by_contra hxB
  -- a minimal `x₁ = x P ∉ B` with `x₁ J ⊆ B`
  obtain ⟨P, hPB, hPJ⟩ : ∃ P : R, op (x * P) ∉ B ∧ ∀ j ∈ J, op (x * P * j) ∈ B := by
    by_contra h
    push Not at h
    refine chain hT (fun P => op (x * P) ∉ B) (by simpa using hxB) (fun P hP => ?_)
      (by simp)
    obtain ⟨j, hj, hne⟩ := h P hP
    exact ⟨j, hj, by rwa [← mul_assoc]⟩
  apply hno (x * P)
  refine ⟨fun h0 => hPB (by rw [h0, op_zero]; exact B.zero_mem), fun a ha => ?_⟩
  obtain ⟨b, c, hb, hc, rfl⟩ := in_right hIN B (Ideal.span {op (x * P)}) a fun y hyB hyC => by
    obtain ⟨q, rfl⟩ := op_mem_span_iff.1 hyC
    rcases IsLocalRing.isUnit_or_mem_jacobson q with ⟨u, rfl⟩ | hq
    · exfalso
      apply hPB
      have : op (x * P) = op (↑u⁻¹ : R) * op (x * P * u) := by
        rw [← op_mul, Units.mul_inv_cancel_right]
      rw [this]
      exact B.mul_mem_left _ hyB
    · rw [← mul_assoc]
      exact ha q hq
  have hbx : b * x = 0 := hx b hb
  have hcx : c * (x * P) = 0 := hc _ (Ideal.mem_span_singleton_self _)
  rw [add_mul, hcx, add_zero, ← mul_assoc, hbx, zero_mul]

/-- **Comparability**: in a local right IN ring, a good `y` (some `z y ∈ l(J) ∖ 0`)
and a bad `u` satisfy `y ∈ (y + u) R`. -/
theorem mem_add_of_good (hIN : P_106.right R) {y u z : R} (hu : Bad u)
    (hzJ : ∀ j ∈ J, z * y * j = 0) (hzy : z * y ≠ 0) : ∃ t : R, y = (y + u) * t := by
  by_contra hno
  push Not at hno
  obtain ⟨b, c, hb, hc, rfl⟩ := in_right hIN (Ideal.span {op y}) (Ideal.span {op (y + u)}) z
    fun x hx1 hx2 => by
      obtain ⟨q, rfl⟩ := op_mem_span_iff.1 hx1
      obtain ⟨t, ht⟩ := op_mem_span_iff.1 hx2
      rcases IsLocalRing.isUnit_or_mem_jacobson q with ⟨q, rfl⟩ | hq
      · exact absurd (by rw [← mul_assoc, ← ht, Units.mul_inv_cancel_right] :
          y = (y + u) * (t * ↑q⁻¹)) (hno (t * ↑q⁻¹))
      · rw [← mul_assoc]
        exact hzJ q hq
  have hby : b * y = 0 := hb y (Ideal.mem_span_singleton_self _)
  have hcy : c * (y + u) = 0 := hc _ (Ideal.mem_span_singleton_self _)
  have hzy' : (b + c) * y = (-c) * u := by
    rw [add_mul, hby, zero_add, neg_mul, eq_neg_iff_add_eq_zero, ← mul_add, hcy]
  apply hzy
  rw [hzy']
  refine hu.2 _ fun j hj => ?_
  rw [← hzy']
  exact hzJ j hj

/-- **Killing by `J`**: a bad `v` with no nonzero bad `v r` (`r ∈ J`) has `J v = 0`. -/
theorem jac_mul_eq_zero (hT : P_82.left R) (hIN : P_106.right R) {v : R} (hv : Bad v)
    (hmin : ∀ r ∈ J, v * r ≠ 0 → ¬ Bad (v * r)) : ∀ a ∈ J, a * v = 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, hav⟩ := h
  have hu : Bad (a * v) := hv.mul_left hav
  -- `v J ⊆ a v J`
  have h1 : ∀ r ∈ J, ∃ s ∈ J, v * r = a * v * s := by
    intro r hr
    by_cases hvr : v * r = 0
    · exact ⟨0, (Ring.jacobson R).zero_mem, by rw [hvr, mul_zero]⟩
    have hgood := hmin r hr hvr
    obtain ⟨z, hzJ, hzy⟩ : ∃ z : R, (∀ j ∈ J, z * (v * r) * j = 0) ∧ z * (v * r) ≠ 0 := by
      by_contra hz
      push Not at hz
      exact hgood ⟨hvr, hz⟩
    obtain ⟨t, ht⟩ := mem_add_of_good hIN hu hzJ hzy
    rcases IsLocalRing.isUnit_or_mem_jacobson t with ⟨t, rfl⟩ | htJ
    · exfalso
      -- `a v = v r (t⁻¹ - 1)` is bad and of the excluded form
      have hrt : r * (↑t⁻¹ - 1) ∈ J := (Ring.jacobson R).mul_mem_right _ hr
      have heq : v * (r * (↑t⁻¹ - 1)) = a * v := by
        have : v * r * ↑t⁻¹ = v * r + a * v := by
          conv_lhs => rw [ht]
          rw [Units.mul_inv_cancel_right]
        calc v * (r * (↑t⁻¹ - 1)) = v * r * ↑t⁻¹ - v * r := by noncomm_ring
          _ = a * v := by rw [this]; abel
      exact hmin _ hrt (by rw [heq]; exact hav) (by rw [heq]; exact hu)
    · -- `v r (1 - t) = a v t`
      obtain ⟨w, hw⟩ : IsUnit (1 - t) := by
        rcases IsLocalRing.isUnit_or_mem_jacobson (1 - t) with h | h
        · exact h
        · exact absurd ((Ring.jacobson R).add_mem h htJ) (by
            rw [sub_add_cancel]; exact fun h1 => not_isUnit_of_mem h1 isUnit_one)
      refine ⟨t * ↑w⁻¹, (Ring.jacobson R).mul_mem_right _ htJ, ?_⟩
      have h3 : v * r * (1 - t) = a * v * t := by
        rw [mul_sub, mul_one, sub_eq_iff_eq_add]
        conv_lhs => rw [ht]
        noncomm_ring
      calc v * r = v * r * (1 - t) * ↑w⁻¹ := by rw [← hw, Units.mul_inv_cancel_right]
        _ = a * v * (t * ↑w⁻¹) := by rw [h3, mul_assoc]
  -- `v J ⊆ aⁿ v J`
  have h2 : ∀ n : ℕ, ∀ r ∈ J, ∃ s ∈ J, v * r = a ^ n * v * s := by
    intro n
    induction n with
    | zero => exact fun r hr => ⟨r, hr, by simp⟩
    | succ n ih =>
      intro r hr
      obtain ⟨s, hs, hrs⟩ := ih r hr
      obtain ⟨s', hs', hss'⟩ := h1 s hs
      refine ⟨s', hs', ?_⟩
      rw [hrs, mul_assoc, hss', pow_succ]
      noncomm_ring
  obtain ⟨n, hn⟩ := exists_pow_eq_zero hT ha
  obtain ⟨c, hc, hvc⟩ := hv.exists_mul_ne_zero
  obtain ⟨s, -, hs⟩ := h2 n c hc
  exact hvc (by rw [hs, hn, zero_mul, zero_mul])

/-- **The witness.**  A local left perfect right IN ring that is not right dual has `w` with
`J w = 0` and `w c ≠ 0` for some `c ∈ J`. -/
theorem exists_witness (hT : P_82.left R) (hIN : P_106.right R) (hnd : ¬ P_91.right R) :
    ∃ w : R, (∀ a ∈ J, a * w = 0) ∧ ∃ c ∈ J, w * c ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_bad hT hIN hnd
  obtain ⟨v, hv, hmin⟩ := exists_bad_min hT hv₀
  exact ⟨v, jac_mul_eq_zero hT hIN hv hmin, hv.exists_mul_ne_zero⟩

end LocalPerfectIN

end DartLean
