module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingTheorems.T_233
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.Localization.OreCentralMultiple
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.RingTheorems.T_100376

@[expose] public section

universe u

namespace DartLean

/-! # `T_101063` — one-sided V ∧ left FPF ∧ orthogonally finite ⟹ semisimple

"ring is V ring on the left or right AND ring is finitely pseudo-Frobenius on the left AND ring
is orthogonally finite ===> ring is semisimple".

**Citation.**  No published source is known for the rule as a whole.  The Goldie step is
Faith–Page Theorem 3.4(1) + Corollary 3.16B (`T_100376`).

**Proof (left V).**  Let `R` be a left V ring, left FPF and orthogonally finite.
1. *Semiprime*: a left V ring has `J(R) = 0` (`T_233`).
2. *Goldie on both sides*: semiprime + left FPF + orthogonally finite (`T_100376_mirror`).  In
   particular `R` is left nonsingular with finite left uniform dimension.
3. *Boundedness* (`T101063.exists_reg_core`; Faith–Page 1.13B / Herbera–Menal (B) in the form
   needed here): for a regular `a`, the core `C = {x | xR ⊆ Ra}` (the largest two-sided ideal
   in `Ra`) contains a regular element.  By Goldie it suffices that `C` is an essential left
   ideal.  If a left ideal `L` meets `C` trivially then `L ⊆ K = r(C)`, a two-sided ideal with
   `C ∩ K = 0` (semiprime).  The module `R/Ra ⊕ R/K` is then faithful, hence a generator, but
   every map `R/Ra → R` vanishes (`a` is regular) and every image of `R/K` in `R` is killed by
   `K`; so `K · 1 = 0`, `K = 0`, `L = 0`.
4. *Villamayor* (`T101063.eq_top_of_vRing`): over a left V ring, a two-sided ideal `I` containing
   an element `c` with `l(c) = 0` is all of `R`.  Otherwise `I ⊆ M` maximal, `R/M` is injective,
   and the map `Rc → R/M`, `rc ↦ r + M`, extends to `x ↦ x s + M`, so `1 + M = cs + M = M`.
5. So `C = R`: `ba = 1` for some `b`, and `(ab - 1) a = 0` gives `ab = 1`.  Every regular
   element is a unit, so the semiprime left Goldie ring `R` is semisimple
   (`Goldie.isSemisimpleRing_of_forall_isUnit`).

The proof does not need `Q_max(R)` (Faith–Page 3.14A, 3.29; Goodearl 7.20).  Only steps 2–3 use
orthogonal finiteness and FPF; what is really used is "left V ∧ left FPF ∧ semiprime with no
infinite family of orthogonal central idempotents" (`T101063.isSemisimpleRing_of_left`).

**Proof (right V).**  This is `T101063.isSemisimpleRing_of_left_V_right_FPF` applied to `Rᵐᵒᵖ`
(left V ∧ right FPF ∧ orthogonally finite ⟹ semisimple).  `R` is semiprime (a left V ring has
`J(R) = 0`, `T_233`), so semiprime + right FPF + orthogonally finite makes it Goldie on both sides
(`T_100376`, Faith–Page 3.4(1)/3.16B).  The boundedness step runs on the FPF side: for regular
`a`, the largest two-sided ideal `{x | Rx ⊆ aR}` inside `aR` contains a regular element
(`T101063.exists_reg_core` applied to `Rᵐᵒᵖ`).  Villamayor's lemma for the left V ring
(`T101063.eq_top_of_vRing`) makes that ideal all of `R`, so `ab = 1`, and `a (ba - 1) = 0` gives
`ba = 1` (`T101063.isUnit_of_right`).  Every regular element is a unit, so the semiprime left
Goldie ring `R` is semisimple.

The mirror (right FPF) is `T_101063_right`.
-/

namespace T101063

variable {B : Type u} [Ring B]

/-- **Villamayor's lemma** (left V ring): a two-sided ideal containing an element `c` with
`l(c) = 0` is the whole ring. -/
theorem eq_top_of_vRing (hV : P_75.{u}.left B) {L : Ideal B} (hL : FPFSocle.RightClosed L)
    {c : B} (hcL : c ∈ L) (hc : ∀ r : B, r * c = 0 → r = 0) : L = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hne
  have : IsSimpleModule B (B ⧸ M) :=
    isSimpleModule_iff_isCoatom.mpr ((Ideal.isMaximal_def).mp hM)
  have hB : Module.Baer B (B ⧸ M) := P75.baer_of_simple hV
  let φ : B →ₗ[B] B := LinearMap.mulRight B c
  have hφ : Function.Injective φ := fun x y h => by
    have h' : x * c = y * c := h
    exact sub_eq_zero.mp (hc _ (by rw [sub_mul, h', sub_self]))
  let e : B ≃ₗ[B] LinearMap.range φ := LinearEquiv.ofInjective φ hφ
  let g : LinearMap.range φ →ₗ[B] B ⧸ M := M.mkQ ∘ₗ e.symm.toLinearMap
  obtain ⟨g', hg'⟩ := hB (LinearMap.range φ) g
  have hc' : c ∈ LinearMap.range φ := ⟨1, one_mul c⟩
  have he : e.symm ⟨c, hc'⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext
    simp [e, φ]
  have h1 : g' c = Submodule.Quotient.mk 1 := by
    rw [hg' c hc']
    simp [g, he]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective M (g' 1)
  have h2 : g' c = Submodule.Quotient.mk (c * s) := by
    rw [← smul_eq_mul, Submodule.Quotient.mk_smul, hs, ← map_smul, smul_eq_mul, mul_one]
  have h3 : (1 : B) - c * s ∈ M := (Submodule.Quotient.eq M).mp (h1.symm.trans h2)
  have h4 : c * s ∈ M := hLM (hL c hcL s)
  apply hM.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa using M.add_mem h3 h4

/-- **Boundedness for left FPF** (semiprime, left nonsingular, finite left uniform dimension):
for regular `a`, the largest two-sided ideal inside `B a` contains a regular element. -/
theorem exists_reg_core (hsemi : P_11 B) (hns : IsLeftNonsingular B)
    (hdim : HasFiniteUniformDimension B B) (hfpf : P_79.{u}.left B) {a : B}
    (ha : a ∈ nonZeroDivisors B) :
    ∃ c ∈ nonZeroDivisors B, ∀ t, c * t ∈ Ideal.span {a} := by
  set E : Ideal B := Ideal.span {a}
  set C : Ideal B := FPFSocle.core E
  suffices hC : IsEssential C by
    obtain ⟨c, hcC, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hC
    exact ⟨c, hc, hcC⟩
  intro L hL hCL
  let K : Ideal B :=
    { carrier := {y | ∀ x ∈ C, x * y = 0}
      add_mem' := fun hy hz x hx => by rw [mul_add, hy x hx, hz x hx, add_zero]
      zero_mem' := fun x _ => mul_zero x
      smul_mem' := fun r y hy x hx => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hy _ (FPFSocle.rightClosed_core E x hx r) }
  have hmemK : ∀ y, y ∈ K ↔ ∀ x ∈ C, x * y = 0 := fun _ => Iff.rfl
  have hKrc : ∀ y ∈ K, ∀ t, y * t ∈ K := fun y hy t x hx => by
    rw [← mul_assoc, (hmemK y).1 hy x hx, zero_mul]
  have hLK : L ≤ K := fun y hy x hx => by
    have hm : x * y ∈ C ⊓ L := ⟨FPFSocle.rightClosed_core E x hx y, L.smul_mem x hy⟩
    rw [hCL, Submodule.mem_bot] at hm
    exact hm
  apply hL
  rw [eq_bot_iff]
  refine le_trans hLK fun y hy => ?_
  rw [Submodule.mem_bot]
  -- The faithful module `B/E × B/K`.
  have hfaith : FaithfulSMul B ((B ⧸ E) × (B ⧸ K)) := by
    refine ⟨fun {r r'} h => ?_⟩
    have hd : ∀ m : (B ⧸ E) × (B ⧸ K), (r - r') • m = 0 := fun m => by
      rw [sub_smul, h m, sub_self]
    have hdC : r - r' ∈ C := fun t => by
      have := congrArg Prod.fst (hd (Submodule.Quotient.mk t, 0))
      rw [Prod.smul_fst, ← Submodule.Quotient.mk_smul, smul_eq_mul] at this
      exact (Submodule.Quotient.mk_eq_zero E).mp this
    have hdK : r - r' ∈ K := by
      have := congrArg Prod.snd (hd (0, Submodule.Quotient.mk 1))
      rw [Prod.smul_snd, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this
      exact (Submodule.Quotient.mk_eq_zero K).mp this
    refine sub_eq_zero.mp (hsemi _ fun s => ?_)
    exact (hmemK _).1 hdK _ (FPFSocle.rightClosed_core E _ hdC s)
  obtain ⟨n, f, hf⟩ := hfpf ((B ⧸ E) × (B ⧸ K)) inferInstance hfaith
  -- `f` kills the `B/E` coordinates.
  have hk : ∀ k, f (Pi.single k (Submodule.Quotient.mk 1, 0)) = 0 := fun k => by
    have h0 : a • (Pi.single k (Submodule.Quotient.mk 1, 0) : Fin n → (B ⧸ E) × (B ⧸ K)) = 0 := by
      rw [← Pi.single_smul, Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        mul_one, (Submodule.Quotient.mk_eq_zero E).mpr (Ideal.mem_span_singleton_self a),
        Prod.mk_zero_zero, Pi.single_zero]
    have := congrArg f h0
    rw [map_smul, map_zero, smul_eq_mul] at this
    exact (mem_nonZeroDivisors_iff.mp ha).1 _ this
  have hE : ∀ k (x : B ⧸ E), f (Pi.single k (x, 0)) = 0 := fun k x => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective E x
    have : (Pi.single k (Submodule.Quotient.mk w, 0) : Fin n → (B ⧸ E) × (B ⧸ K)) =
        w • (Pi.single k (Submodule.Quotient.mk 1, 0)) := by
      rw [← Pi.single_smul, Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        mul_one]
    rw [this, map_smul, hk, smul_zero]
  obtain ⟨v, hv⟩ := hf 1
  have hyv : y • v = fun k => ((y • v k).1, 0) := by
    funext k
    refine Prod.ext rfl ?_
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective K (v k).2
    change y • (v k).2 = 0
    rw [← hw, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    exact (Submodule.Quotient.mk_eq_zero K).mpr (hKrc y hy w)
  have := congrArg f hyv
  rw [map_smul, hv, smul_eq_mul, mul_one, ← Finset.univ_sum_single (fun k => ((y • v k).1, 0)),
    map_sum] at this
  simpa [hE] using this

/-- **Left V ∧ left FPF ∧ semiprime left Goldie ⟹ every regular element is a unit.** -/
theorem isUnit_of_left (hV : P_75.{u}.left B) (hsemi : P_11 B) (hns : IsLeftNonsingular B)
    (hdim : HasFiniteUniformDimension B B) (hfpf : P_79.{u}.left B) {a : B}
    (ha : a ∈ nonZeroDivisors B) : IsUnit a := by
  obtain ⟨c, hc, hcE⟩ := exists_reg_core hsemi hns hdim hfpf ha
  have htop := eq_top_of_vRing hV (FPFSocle.rightClosed_core (Ideal.span {a}))
    (c := c) hcE (mem_nonZeroDivisors_iff.mp hc).2
  have h1 : (1 : B) ∈ FPFSocle.core (Ideal.span {a}) := htop ▸ Submodule.mem_top
  obtain ⟨b, hba⟩ := Ideal.mem_span_singleton'.mp (h1 1)
  rw [mul_one] at hba
  have hab : a * b = 1 := by
    refine sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).2 _ ?_)
    rw [sub_mul, mul_assoc, hba, mul_one, one_mul, sub_self]
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- **Left V ∧ right FPF ∧ semiprime right Goldie ⟹ every regular element is a unit.** -/
theorem isUnit_of_right (hV : P_75.{u}.left B) (hsemi : P_11 Bᵐᵒᵖ)
    (hns : IsLeftNonsingular Bᵐᵒᵖ) (hdim : HasFiniteUniformDimension Bᵐᵒᵖ Bᵐᵒᵖ)
    (hfpf : P_79.{u}.right B) {a : B} (ha : a ∈ nonZeroDivisors B) : IsUnit a := by
  have ha' : MulOpposite.op a ∈ nonZeroDivisors Bᵐᵒᵖ :=
    DartLean.op_mem_nonZeroDivisors ha
  obtain ⟨c', hc', hcE⟩ := exists_reg_core hsemi hns hdim hfpf ha'
  -- `L = {x | ∀ t, t x ∈ a B}`, a two-sided ideal containing `unop c'`.
  let L : Ideal B :=
    { carrier := {x | ∀ t, ∃ b, t * x = a * b}
      add_mem' := fun {x y} hx hy t => by
        obtain ⟨b₁, h₁⟩ := hx t
        obtain ⟨b₂, h₂⟩ := hy t
        exact ⟨b₁ + b₂, by rw [mul_add, mul_add, h₁, h₂]⟩
      zero_mem' := fun _ => ⟨0, by rw [mul_zero, mul_zero]⟩
      smul_mem' := fun r x hx t => by
        obtain ⟨b, hb⟩ := hx (t * r)
        exact ⟨b, by rw [smul_eq_mul, ← mul_assoc, hb]⟩ }
  have hLrc : FPFSocle.RightClosed L := fun x hx u t => by
    obtain ⟨b, hb⟩ := hx t
    exact ⟨b * u, by rw [← mul_assoc, hb, mul_assoc]⟩
  have hcL : MulOpposite.unop c' ∈ L := fun t => by
    obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.mp (hcE (MulOpposite.op t))
    exact ⟨MulOpposite.unop b', by
      simpa using congrArg MulOpposite.unop hb'.symm⟩
  have hcreg := DartLean.unop_mem_nonZeroDivisors hc'
  have htop := eq_top_of_vRing hV hLrc hcL (mem_nonZeroDivisors_iff.mp hcreg).2
  have h1 : (1 : B) ∈ L := htop ▸ Submodule.mem_top
  obtain ⟨b, hab⟩ := h1 1
  rw [mul_one] at hab
  have hba : b * a = 1 := by
    refine sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).1 _ ?_)
    rw [mul_sub, ← mul_assoc, ← hab, one_mul, mul_one, sub_self]
  exact ⟨⟨a, b, hab.symm, hba⟩, rfl⟩

/-- **Left V ∧ left FPF ∧ semiprime with no infinite orthogonal central idempotents ⟹
semisimple.** -/
theorem isSemisimpleRing_of_left (hV : P_75.{u}.left B) (hfpf : P_79.{u}.left B)
    (hcf : FPFGoldie.NoInfCentralOrth B) : IsSemisimpleRing B := by
  have hsemi : P_11 B :=
    Goldie.semiprime_of_jacobson_eq_bot (T_233Aux.T_233_jacobson_eq_bot_of_vRing hV)
  obtain ⟨hGl, -⟩ := FPFGoldie.P_86_left_and_right_of_fpf hsemi hfpf hcf
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi hGl.2
  exact Goldie.isSemisimpleRing_of_forall_isUnit hsemi hns hGl.1 fun a ha =>
    isUnit_of_left hV hsemi hns hGl.1 hfpf ha

/-- **Left V ∧ right FPF ∧ orthogonally finite ⟹ semisimple.** -/
theorem isSemisimpleRing_of_left_V_right_FPF (hV : P_75.{u}.left B) (h79 : P_79.{u}.right B)
    (h39 : P_39 B) : IsSemisimpleRing B := by
  have hsemi : P_11 B :=
    Goldie.semiprime_of_jacobson_eq_bot (T_233Aux.T_233_jacobson_eq_bot_of_vRing hV)
  have hsemi' : P_11 Bᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' B P_11).1 hsemi
  obtain ⟨hGl, hGr⟩ := T_100376 ⟨h79, hsemi, h39⟩
  have hGr' : P_86.left Bᵐᵒᵖ := (RingProperty.right_iff_left_op B).1 hGr
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi hGl.2
  have hns' := Goldie.isLeftNonsingular_of_semiprime hsemi' hGr'.2
  exact Goldie.isSemisimpleRing_of_forall_isUnit hsemi hns hGl.1 fun a ha =>
    isUnit_of_right hV hsemi' hns' hGr'.1 h79 ha

end T101063

variable {R : Type u} [Ring R]

/-- **T_101063** (`4:75 ∧ 2:79 ∧ 0:39 ⟹ 0:5`): *V ring on the left or right ∧ left FPF ∧
orthogonally finite ⟹ semisimple.* -/
@[dart_ring_theorem]
theorem T_101063 :
    (P_75.{u}.left R ∨ P_75.{u}.right R) ∧ P_79.{u}.left R ∧ P_39 R → P_5 R := by
  rintro ⟨hV | hV, h79, h39⟩
  · exact T101063.isSemisimpleRing_of_left hV h79 (FPFGoldie.noInfCentralOrth_of_P_39 h39)
  · have h := T101063.isSemisimpleRing_of_left_V_right_FPF (B := Rᵐᵒᵖ)
      ((RingProperty.right_iff_left_op R).1 hV) ((RingProperty.left_iff_right_op R).1 h79)
      ((SymmetricRingProperty.symmetric_iff' R P_39).1 h39)
    exact (SymmetricRingProperty.symmetric_iff' R P_5).2 h

/-- **T_101063, mirror** (`4:75 ∧ 3:79 ∧ 0:39 ⟹ 0:5`). -/
theorem T_101063_right :
    (P_75.{u}.left R ∨ P_75.{u}.right R) ∧ P_79.{u}.right R ∧ P_39 R → P_5 R := by
  rintro ⟨hV, h79, h39⟩
  have h := T_101063 (R := Rᵐᵒᵖ) ⟨hV.symm.imp (RingProperty.right_iff_left_op R).1
      (RingProperty.left_iff_right_op R).1, (RingProperty.right_iff_left_op R).1 h79,
    (SymmetricRingProperty.symmetric_iff' R P_39).1 h39⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_5).2 h

end DartLean
