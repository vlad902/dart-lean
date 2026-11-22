module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.Localization.MaximalQuotientRingNonsingular
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

namespace DartLean

/-! # `T_100545` — a semiprimitive two-sided FI-injective ring is von Neumann regular

**No citation.**  The argument is original to this project; it is formalized here in the left-handed mirror, with `Q = Qˡ_max(R)`.

* **Step 0.**  For a left (right) P-injective ring the left (right) singular ideal is `J(R)`
  (Nicholson–Yousif, *Quasi-Frobenius Rings*, Thm 5.14, `PInjectiveSingular.lean`); FI-injective
  rings are P-injective (`T_160`).  So `J = 0` makes `R` nonsingular on both sides, and
  `Q = Qˡ_max(R)` is von Neumann regular (Johnson–Utumi).
* **Steps 1–2** (`exists_idem`, `exists_idem_op`).  For `a ∈ R`, left FI applied to the projection
  `Ra ⊕ C → Ra` (`C` a complement) gives an idempotent `c` with `ac = a` and `Ra` essential in
  `Rc`; right FI gives an idempotent `d` with `da = a` and `aR` essential in `dR`.
* **Step 3.**  With `aqa = a` in `Q`: `c = cqa` (an element `c(1 - qa) ≠ 0` would pull back to a
  nonzero element of `Rc` meeting `Ra` in `0`) and `d = aqd` (if `xa = 0` with `x ∈ Q` then
  `xd = 0`: for `t x = u ∈ R`, `r(ud)` is essential, so `ud ∈ Z_r = 0`).
* **Steps 4–5.**  `y = cqd` has `ya = c`, `ay = d`, `cy = y`.  Right multiplication by `y` maps
  the essential left ideal `T = Ra ⊕ R(1 - c)` onto `Rd`, so left FI gives `z ∈ R` with
  `tz = ty` on `T`; `T` is dense, so `z = y ∈ R` and `aza = da = a`. -/

open MulOpposite

namespace FIJacobsonRegular

variable {S : Type u} [Ring S]

/-- **Step 0**: a semiprimitive left FI-injective ring is left nonsingular (`Z_l = J`,
Nicholson–Yousif Thm 5.14). -/
theorem isLeftNonsingular_of_p108 (hJ : Ring.jacobson S = ⊥) (h : P_108.left S) :
    IsLeftNonsingular S := by
  intro x hx
  have hxJ := mem_jacobson_of_isEssential_leftAnnihilator_pInjective (T_160 h) hx
  rw [hJ] at hxJ
  exact hxJ

/-- **Step 1**: in a left FI-injective, left nonsingular ring every `a` has an idempotent `c`
with `ac = a` such that `Ra` is essential in `Rc`. -/
theorem exists_idem (h : P_108.left S) (hns : IsLeftNonsingular S) (a : S) :
    ∃ c : S, c * c = c ∧ a * c = a ∧
      ∀ x : S, x * c = x → x ≠ 0 → ∃ r s : S, r * x = s * a ∧ s * a ≠ 0 := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential (Ideal.span {a} : Ideal S)
  obtain ⟨c, hcC, hca⟩ := FIInjective.exists_mul_of_disjoint h hdisj.symm ⟨{a}, by simp⟩
  have hac : a * c = a := hca a (Ideal.mem_span_singleton_self a)
  have htc : ∀ t ∈ Ideal.span {a} ⊔ C, ∃ s, t * c = s * a := by
    intro t ht
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hl
    exact ⟨s, by rw [add_mul, hcC k hk, add_zero, hca _ hl]⟩
  have hidem : c * c = c := by
    have h0 : c - c * c = 0 := hns _ (IsEssential.mono (fun t ht => by
      rw [mem_leftAnnihilator_singleton]
      obtain ⟨s, hs⟩ := htc t ht
      rw [mul_sub, ← mul_assoc, hs, mul_assoc, hac, sub_self]) hess)
    exact (sub_eq_zero.mp h0).symm
  refine ⟨c, hidem, hac, fun x hxc hx0 => ?_⟩
  have hK : (Ideal.span {x} : Ideal S) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0
  obtain ⟨y, ⟨hyT, hyx⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hK)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyx
  obtain ⟨s, hs⟩ := htc _ hyT
  have hrs : r * x = s * a := by rw [← hs, mul_assoc, hxc]
  exact ⟨r, s, hrs, hrs ▸ hy0⟩

/-- **Step 2** (mirror of Step 1): in a right FI-injective, right nonsingular ring every `a` has
an idempotent `d` with `da = a` such that `aR` is essential in `dR`. -/
theorem exists_idem_op (h : P_108.right S) (hns : IsLeftNonsingular Sᵐᵒᵖ) (a : S) :
    ∃ d : S, d * d = d ∧ d * a = a ∧
      ∀ x : S, d * x = x → x ≠ 0 → ∃ r s : S, x * r = a * s ∧ a * s ≠ 0 := by
  obtain ⟨c, h1, h2, h3⟩ := exists_idem (S := Sᵐᵒᵖ) h hns (op a)
  refine ⟨c.unop, by simpa using congrArg unop h1, by simpa using congrArg unop h2,
    fun x hx hx0 => ?_⟩
  obtain ⟨r, s, hrs, hs0⟩ := h3 (op x) (by simpa using congrArg op hx) (by simpa using hx0)
  exact ⟨r.unop, s.unop, by simpa using congrArg unop hrs,
    fun hc => hs0 (by simpa using congrArg op hc)⟩

/-- Right nonsingularity, elementwise: if `r(z)` meets every nonzero principal right ideal `yS`
nontrivially then `z = 0`. -/
theorem eq_zero_of_rightEssential (hns : IsLeftNonsingular Sᵐᵒᵖ) {z : S}
    (h : ∀ y : S, y ≠ 0 → ∃ s : S, y * s ≠ 0 ∧ z * (y * s) = 0) : z = 0 := by
  have hz : op z = 0 := hns (op z) (isEssential_of_forall_exists_mul fun x hx => by
    rw [exists_congr fun _ => and_comm]
    obtain ⟨s, hs0, hzs⟩ := h x.unop (by simpa using hx)
    refine ⟨op s, ?_, ?_⟩
    · rw [mem_leftAnnihilator_singleton]
      apply unop_injective
      simpa [mul_assoc] using hzs
    · intro hc
      apply hs0
      simpa using congrArg unop hc)
  simpa using hz

/-- Left-handed form: a ring that is FI-injective on both sides and
nonsingular on both sides is von Neumann regular. -/
theorem isVonNeumannRegular_of_p108 (hl : P_108.left S) (hr : P_108.right S)
    (hns : IsLeftNonsingular S) (hnsop : IsLeftNonsingular Sᵐᵒᵖ) : IsVonNeumannRegular S := by
  classical
  let ι : S →+* MaxLeftQuotientRing S := MaxLeftQuotientRing.ofRing
  have hι : Function.Injective ι := MaxLeftQuotientRing.ofRing_injective
  intro a
  obtain ⟨c, hcc, hac, hcess⟩ := exists_idem hl hns a
  obtain ⟨d, hdd, hda, hdess⟩ := exists_idem_op hr hnsop a
  obtain ⟨q, hq⟩ := MaxLeftQuotientRing.isVonNeumannRegular hns (ι a)
  have hιac : ι a * ι c = ι a := by rw [← map_mul, hac]
  have hιcc : ι c * ι c = ι c := by rw [← map_mul, hcc]
  have hιda : ι d * ι a = ι a := by rw [← map_mul, hda]
  have hqa : q * ι a * (q * ι a) = q * ι a := by
    rw [show q * ι a * (q * ι a) = q * (ι a * q * ι a) by noncomm_ring, ← hq]
  -- Step 3a: `c = c q a`.
  have h3a : ι c * (1 - q * ι a) = 0 := by
    by_contra hne
    obtain ⟨d', b, hdb, hb0⟩ := MaxLeftQuotientRing.exists_ofRing_mul_eq_ne_zero hne
    have hbc : b * c = b := by
      apply hι
      rw [map_mul, ← hdb]
      have : ι c * (1 - q * ι a) * ι c = ι c * (1 - q * ι a) := by
        rw [show ι c * (1 - q * ι a) * ι c = ι c * ι c - ι c * q * (ι a * ι c) by noncomm_ring,
          hιac, hιcc]
        noncomm_ring
      rw [mul_assoc, this]
    obtain ⟨r, s, hrs, hs0⟩ := hcess b hbc hb0
    apply hs0
    apply hι
    have h1 : ι (s * a) * (q * ι a) = ι (s * a) := by
      rw [map_mul, mul_assoc, ← mul_assoc (ι a), ← hq]
    have h2 : ι (s * a) * (q * ι a) = 0 := by
      rw [← hrs, map_mul, ← hdb,
        show ι r * (ι d' * (ι c * (1 - q * ι a))) * (q * ι a)
          = ι r * ι d' * ι c * (q * ι a - q * ι a * (q * ι a)) by noncomm_ring, hqa, sub_self,
        mul_zero]
    rw [← h1, h2, map_zero]
  -- Step 3b: `d = a q d`.
  have h3b : (1 - ι a * q) * ι d = 0 := by
    obtain ⟨f, hf⟩ := MaxLeftQuotientRing.mk_surjective (1 - ι a * q)
    rw [← hf]
    refine MaxLeftQuotientRing.eq_zero_of_forall_ofRing_mul_eq_zero f.dense fun t ht => ?_
    set u := f.toFun t with hu
    have htu : ι t * MaxLeftQuotientRing.mk f = ι u := MaxLeftQuotientRing.ofRing_mul_mk f ht
    have hua : u * a = 0 := by
      apply hι
      rw [map_mul, ← htu, hf, mul_assoc, sub_mul, one_mul, ← hq, sub_self, mul_zero, map_zero]
    have hud : u * d = 0 := by
      refine eq_zero_of_rightEssential hnsop fun y hy => ?_
      by_cases hdy : d * y = 0
      · exact ⟨1, by rwa [mul_one], by rw [mul_one, mul_assoc, hdy, mul_zero]⟩
      · obtain ⟨r, s, hrs, _⟩ := hdess (d * y) (by rw [← mul_assoc, hdd]) hdy
        refine ⟨r, fun hyr => ?_, ?_⟩
        · apply ‹a * s ≠ 0›
          rw [← hrs, mul_assoc, hyr, mul_zero]
        · rw [mul_assoc, ← mul_assoc d, hrs, ← mul_assoc, hua, zero_mul]
    rw [← mul_assoc, htu, ← map_mul, hud, map_zero]
  -- Step 4: `y = c q d`.
  set y : MaxLeftQuotientRing S := ι c * q * ι d with hy
  have hya : y * ι a = ι c := by
    rw [hy, mul_assoc, hιda]
    have := h3a
    rw [mul_sub, mul_one, sub_eq_zero] at this
    rw [mul_assoc]; exact this.symm
  have hay : ι a * y = ι d := by
    rw [hy, ← mul_assoc, ← mul_assoc, hιac]
    have := h3b
    rw [sub_mul, one_mul, sub_eq_zero] at this
    rw [← this]
  have hcy : ι c * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, hιcc]
  -- Step 5: the essential left ideal `T = Ra ⊕ R(1 - c)`.
  set T : Ideal S := Ideal.span {a} ⊔ Ideal.span {1 - c} with hT
  have hTess : IsEssential T := by
    refine isEssential_of_forall_exists_mul fun x hx0 => ?_
    rw [exists_congr fun _ => and_comm]
    by_cases hxc : x * c = 0
    · refine ⟨1, Submodule.mem_sup_right ?_, by rwa [one_mul]⟩
      refine Ideal.mem_span_singleton'.mpr ⟨x, ?_⟩
      rw [mul_sub, mul_one, hxc, sub_zero, one_mul]
    · obtain ⟨r, s, hrs, hs0⟩ := hcess (x * c) (by rw [mul_assoc, hcc]) hxc
      refine ⟨r, ?_, fun h0 => hs0 ?_⟩
      · have : r * x = s * a + r * x * (1 - c) := by
          rw [← hrs]; noncomm_ring
        rw [this]
        exact T.add_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩))
          (Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r * x, rfl⟩))
      · rw [← hrs, ← mul_assoc, h0, zero_mul]
  have hex : ∀ t ∈ T, ∃ r : S, ι t * y = ι (r * d) := by
    intro t ht
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hl
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hk
    refine ⟨r, ?_⟩
    simp only [map_add, map_mul, map_sub, map_one, add_mul, sub_mul, mul_assoc, hay, one_mul, hcy,
      sub_self, mul_zero, add_zero]
  choose! ρ hρ using hex
  have hval : ∀ t ∈ T, ι (ρ t * d) = ι t * y := fun t ht => (hρ t ht).symm
  let F : T →ₗ[S] S :=
    { toFun := fun t => ρ t * d
      map_add' := fun t t' => hι (by
        rw [hval _ (t + t').property, map_add, hval _ t'.property, hval _ t.property, Submodule.coe_add, map_add,
          add_mul])
      map_smul' := fun r t => hι (by
        rw [hval _ (r • t).property, RingHom.id_apply, smul_eq_mul, map_mul, hval _ t.property,
          Submodule.coe_smul, smul_eq_mul, map_mul, mul_assoc]) }
  have hFa : F ⟨a, Submodule.mem_sup_left (Ideal.mem_span_singleton_self a)⟩ = d :=
    hι (by
      rw [show F _ = ρ a * d from rfl,
        hval a (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a)), hay])
  have hrange : LinearMap.range F = Ideal.span {d} := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      exact Ideal.mem_span_singleton'.mpr ⟨ρ t, rfl⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact ⟨_, hFa⟩
  obtain ⟨z, hz⟩ := (FIInjective.extends_iff_exists_mul F).mp
    (hl T F (by rw [hrange]; exact ⟨{d}, by simp⟩))
  have hzy : ι z = y := by
    rw [← sub_eq_zero]
    refine MaxLeftQuotientRing.eq_zero_of_forall_ofRing_mul_eq_zero
      (isDenseLeftIdeal_of_isEssential hns hTess) fun t ht => ?_
    rw [mul_sub, ← map_mul, ← hz t ht, show F ⟨t, ht⟩ = ρ t * d from rfl, hval t ht, sub_self]
  refine ⟨z, hι ?_⟩
  rw [map_mul, map_mul, hzy, hay, hιda]

end FIJacobsonRegular

variable {R : Type u} [Ring R]

/-- **T_100545** (side codes `0 ∧ 1 ⟹ 0`): *semiprimitive ∧ FI-injective on both sides ⟹ von
Neumann regular*. -/
@[dart_ring_theorem]
theorem T_100545 : P_6 R ∧ P_108.left R ∧ P_108.right R → P_14 R := fun ⟨hJ, hl, hr⟩ =>
  FIJacobsonRegular.isVonNeumannRegular_of_p108 hl hr
    (FIJacobsonRegular.isLeftNonsingular_of_p108 hJ hl)
    (FIJacobsonRegular.isLeftNonsingular_of_p108 ((SymmetricRingProperty.symmetric_iff R P_6).mp hJ)
      hr)

end DartLean
