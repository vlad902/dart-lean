module

public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.VRing

@[expose] public section

namespace DartLean

universe u

/-! # Right V ring + one extra hypothesis ⟹ right nonsingular

Shared toolkit for `T_100795`, `T_100796` and `T_101084`.

Everything here is stated **left-handed** on a ring `S` (`P_75.left S`, the left singular ideal
`Z = {z | l(z) essential}`); the DaRT-shaped theorems apply it to `S = Rᵐᵒᵖ`.

**Core identity.**  Let `S` be a left V ring and `z ∈ Z`.  Since `Z` is a two-sided ideal and a left
V ring is fully left idempotent, `z = w z` with `w ∈ Z` (`exists_mem_mul_eq_of_vRing`, from
`exists_mem_mul_self_of_vRing`).  Put `v = 1 - w`.  Then `v z = 0`, and
* `r(v) ⊆ Z`: `v a = 0` gives `a = w a ∈ Z` (`isEssential_of_one_sub_mul_eq_zero`);
* `l(v) = 0`: `y v = 0` gives `y = y w`, and `S y ∩ l(w) = 0` with `l(w)` essential
  (`eq_zero_of_mul_one_sub_eq_zero`);
* `Z` contains no nonzero idempotent (`eq_zero_of_isIdempotentElem_of_isEssential`).

Each extra hypothesis then kills `z`:
* right Rickart (`r(v) = eS`): `e ∈ Z` is idempotent, so `e = 0` and `z = e z = 0`;
* ACC on principal right ideals: the chain `w₀ = z`, `wₙ = wₙ₊₁ wₙ` (`wₙ ∈ Z`) stops, giving an
  idempotent `wₙ₊₁ ∈ Z`, hence `wₙ₊₁ = 0`, and descending gives `z = 0`;
* left co-Hopfian (`l(x) = 0 ⟹ x` unit): `v` is a unit and `v z = 0`. -/

namespace VRingRightNonsingular

variable {S : Type u} [Ring S]

/-- In a left V ring, every `z` of the left singular ideal satisfies `z = w * z` for some `w` of the
left singular ideal (full left idempotence applied to the two-sided ideal `Z`). -/
theorem exists_mem_mul_eq_of_vRing (hV : P_75.left S) {z : S}
    (hz : IsEssential (leftAnnihilator {z})) :
    ∃ w : S, IsEssential (leftAnnihilator {w}) ∧ z = w * z := by
  obtain ⟨u, hu, h⟩ := exists_mem_mul_self_of_vRing (R := S) hV
    (I := singularSubmodule S S)
    (fun x hx r => mem_singularSubmodule_self.mpr
      (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.mp hx) r))
    (mem_singularSubmodule_self.mpr hz)
  exact ⟨u, mem_singularSubmodule_self.mp hu, h⟩

/-- The left singular ideal contains no nonzero idempotent: `S e ∩ l(e) = 0`. -/
theorem eq_zero_of_isIdempotentElem_of_isEssential {e : S} (he : IsIdempotentElem e)
    (hz : IsEssential (leftAnnihilator {e})) : e = 0 := by
  by_contra h0
  have hspan : Submodule.span S {e} ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using h0
  refine hz _ hspan (eq_bot_iff.mpr fun v hv => ?_)
  obtain ⟨hvl, hvs⟩ := Submodule.mem_inf.mp hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvs
  have h1 : r • e * e = 0 := mem_leftAnnihilator_singleton.mp hvl
  rw [smul_eq_mul, mul_assoc, he.eq] at h1
  simp [smul_eq_mul, h1]

/-- If `w` lies in the left singular ideal, so does every `a` with `(1 - w) * a = 0`
(`a = w * a`). -/
theorem isEssential_of_one_sub_mul_eq_zero {w a : S} (hw : IsEssential (leftAnnihilator {w}))
    (ha : (1 - w) * a = 0) : IsEssential (leftAnnihilator {a}) := by
  have h : a = w * a := by
    rw [sub_mul, one_mul, sub_eq_zero] at ha
    exact ha
  rw [h]
  exact isEssential_leftAnnihilator_mul_right hw a

/-- If `w` lies in the left singular ideal, then `l(1 - w) = 0`. -/
theorem eq_zero_of_mul_one_sub_eq_zero {w y : S} (hw : IsEssential (leftAnnihilator {w}))
    (hy : y * (1 - w) = 0) : y = 0 := by
  have hyw : y = y * w := by
    rw [mul_sub, mul_one, sub_eq_zero] at hy
    exact hy
  by_contra h0
  have hspan : Submodule.span S {y} ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using h0
  refine hw _ hspan (eq_bot_iff.mpr fun v hv => ?_)
  obtain ⟨hvl, hvs⟩ := Submodule.mem_inf.mp hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvs
  have h1 : r • y * w = 0 := mem_leftAnnihilator_singleton.mp hvl
  rw [smul_eq_mul, mul_assoc, ← hyw] at h1
  simp [smul_eq_mul, h1]

/-- **Core of T_100795** (left-handed): a left V ring in which every right annihilator `r(x)` is
`e S` for an idempotent `e` (right Rickart) is left nonsingular. -/
theorem isLeftNonsingular_of_rickart (hV : P_75.left S)
    (hR : ∀ x : S, ∃ e : S, IsIdempotentElem e ∧ x * e = 0 ∧ ∀ a : S, x * a = 0 → a = e * a) :
    IsLeftNonsingular S := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := exists_mem_mul_eq_of_vRing hV hz
  have hvz : (1 - w) * z = 0 := by rw [sub_mul, one_mul, ← hzw, sub_self]
  obtain ⟨e, he, hve, hann⟩ := hR (1 - w)
  have he0 : e = 0 :=
    eq_zero_of_isIdempotentElem_of_isEssential he (isEssential_of_one_sub_mul_eq_zero hw hve)
  rw [hann z hvz, he0, zero_mul]

/-- **Core of T_100796** (left-handed): a left V ring with ACC on principal right ideals (phrased on
sequences: if `fₙ ∈ fₙ₊₁ S` for all `n` then some `fₙ₊₁ ∈ fₙ S`) is left nonsingular. -/
theorem isLeftNonsingular_of_acc (hV : P_75.left S)
    (hacc : ∀ f : ℕ → S, (∀ n, ∃ c, f n = f (n + 1) * c) → ∃ n c, f (n + 1) = f n * c) :
    IsLeftNonsingular S := by
  intro z hz
  let Z := {x : S // IsEssential (leftAnnihilator {x})}
  choose nx hnx hnxeq using fun x : Z => exists_mem_mul_eq_of_vRing hV x.property
  let seq : ℕ → Z := fun n => Nat.rec ⟨z, hz⟩ (fun _ x => ⟨nx x, hnx x⟩) n
  let f : ℕ → S := fun n => (seq n).val
  have hstep : ∀ n, f n = f (n + 1) * f n := fun n => hnxeq (seq n)
  have hf0 : f 0 = z := rfl
  obtain ⟨n, c, hc⟩ := hacc f fun n => ⟨f n, hstep n⟩
  have hidem : IsIdempotentElem (f (n + 1)) := by
    change f (n + 1) * f (n + 1) = f (n + 1)
    have h1 : f (n + 1) * f (n + 1) = f (n + 1) * f n * c := by rw [mul_assoc, ← hc]
    rw [h1, ← hstep n, ← hc]
  have hzero : f (n + 1) = 0 :=
    eq_zero_of_isIdempotentElem_of_isEssential hidem (seq (n + 1)).property
  have hdesc : ∀ k m, f (m + k) = 0 → f m = 0 := by
    intro k
    induction k with
    | zero => intro m h; simpa using h
    | succ k ih =>
      intro m h
      apply ih m
      rw [← add_assoc] at h
      rw [hstep (m + k), h, zero_mul]
  rw [← hf0]
  exact hdesc (n + 1) 0 (by simpa using hzero)

/-- **Core of T_100797** (left-handed): a left V ring in which `l(x) = 0` forces `x` to be a unit
(`P_83`) is left nonsingular. -/
theorem isLeftNonsingular_of_P_83 (hV : P_75.left S) (hco : P_83.left S) :
    IsLeftNonsingular S := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := exists_mem_mul_eq_of_vRing hV hz
  have hvz : (1 - w) * z = 0 := by rw [sub_mul, one_mul, ← hzw, sub_self]
  have hu : IsUnit (1 - w) := hco _ fun y hy => eq_zero_of_mul_one_sub_eq_zero hw hy
  exact hu.mul_right_eq_zero.mp hvz

/-! ### Translating the left-handed `R`-hypotheses to `Rᵐᵒᵖ` -/

variable {R : Type u} [Ring R]

/-- Left Rickart for `R` (`P_72.left R`: each `l(x)` is a summand of `_R R`) is right Rickart for
`Rᵐᵒᵖ`, in the elementwise form used by `isLeftNonsingular_of_rickart`. -/
theorem rickart_op_of_P_72_left (h : P_72.left R) :
    ∀ x : Rᵐᵒᵖ, ∃ e : Rᵐᵒᵖ, IsIdempotentElem e ∧ x * e = 0 ∧ ∀ a : Rᵐᵒᵖ, x * a = 0 → a = e * a := by
  intro x
  obtain ⟨p, hp⟩ := h x.unop
  obtain ⟨e, he, hspan⟩ := exists_isIdempotentElem_span_eq_of_isCompl hp
  have hmem : ∀ a : R, a * x.unop = 0 ↔ a ∈ Ideal.span {e} := by
    intro a
    rw [← hspan, LinearMap.mem_ker, LinearMap.mulRight_apply]
  refine ⟨MulOpposite.op e, ?_, ?_, ?_⟩
  · change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
    rw [← MulOpposite.op_mul, he.eq]
  · apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
    exact (hmem e).mpr (Ideal.subset_span rfl)
  · intro a ha
    have ha' : a.unop * x.unop = 0 := by
      have := congrArg MulOpposite.unop ha
      rwa [MulOpposite.unop_mul, MulOpposite.unop_zero] at this
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ((hmem _).mp ha')
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, ← hs, mul_assoc, he.eq]

/-- ACC on principal left ideals of `R` (`P_88.left R`) is ACC on principal right ideals of `Rᵐᵒᵖ`,
in the sequence form used by `isLeftNonsingular_of_acc`. -/
theorem acc_op_of_P_88_left (h : P_88.left R) :
    ∀ f : ℕ → Rᵐᵒᵖ, (∀ n, ∃ c, f n = f (n + 1) * c) → ∃ n c, f (n + 1) = f n * c := by
  intro f hf
  let I : ℕ → {I : Ideal R // I.IsPrincipal} :=
    fun n => ⟨Ideal.span {(f n).unop}, ⟨⟨(f n).unop, rfl⟩⟩⟩
  have hmono : Monotone I := by
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨c, hc⟩ := hf n
    change Ideal.span {(f n).unop} ≤ Ideal.span {(f (n + 1)).unop}
    rw [Ideal.span_singleton_le_iff_mem, hc, MulOpposite.unop_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp h) ⟨I, hmono⟩
  have heq : I n = I (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hmem : (f (n + 1)).unop ∈ Ideal.span {(f n).unop} := by
    have h1 : (f (n + 1)).unop ∈ (I (n + 1)).val := Ideal.mem_span_singleton_self _
    rwa [← heq] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨n, MulOpposite.op c, MulOpposite.unop_injective ?_⟩
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, hc]

end VRingRightNonsingular

end DartLean
