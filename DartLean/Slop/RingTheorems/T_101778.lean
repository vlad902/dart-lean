module

public import DartLean.Slop.FPF.FPFSocleChainHelpers
public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.RingTheorems.T_101424.SocleTrace
public import Mathlib.RingTheory.Artinian.Module
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

/-! # T_101778 — left FPF and right ACC on principal ideals imply left simple-injectivity

The left socle is a sum of minimal two-sided ideals. In a nonzero homogeneous piece, trace
identities yield rank-one operators on the space of maps from a simple left module into the
piece. ACC on principal right ideals gives a projection and closure under inversion in its
corner. Finite graph trace tests then give the full division-ring corner, and every nonzero
map into the piece generates its multiplicity space by right multiplication. A final trace
test extends the given simple-image map. No published source for the
full implication is known.
-/

universe u

namespace DartLean.FPFSocleACCP

/-! ## The socle action in left FPF rings with right ACC on principal ideals -/

open FPFSocle

variable {R : Type u} [Ring R]

/-- A nonzero two-sided ideal in the left socle with no proper nonzero two-sided subideal. -/
abbrev MinimalBimodule (H : Ideal R) : Prop :=
  H ≠ ⊥ ∧ RightClosed H ∧ H ≤ Ring.socle R ∧
    ∀ K : Ideal R, RightClosed K → K ≤ H → K ≠ ⊥ → K = H

private theorem eq_socle_of_no_disjoint (hfpf : P_79.left R) {H : Ideal R}
    (hH : H ≤ Ring.socle R) (hHr : RightClosed H)
    (hdisj : ∀ K : Ideal R, RightClosed K → K ≤ Ring.socle R → H ⊓ K = ⊥ → K = ⊥) :
    H = Ring.socle R := by
  obtain ⟨L, hLs, hHL, hsHL⟩ := exists_compl_in_socle H
  have hcore := hdisj (core L) (rightClosed_core L) ((core_le L).trans hLs)
    (le_bot_iff.mp ((inf_le_inf_left _ (core_le L)).trans (le_of_eq hHL)))
  obtain ⟨n, a, b, hb, hsum⟩ := exists_one_eq_sum hfpf L fun x hx => by
    have hh : x ∈ core L := hx
    simpa [hcore] using hh
  refine le_antisymm hH fun z hz => ?_
  have hterm : ∀ x ∈ Ring.socle R, ∀ i, x * b i ∈ H := by
    intro x hx i
    obtain ⟨y, hy, l, hl, hyl⟩ := Submodule.mem_sup.mp (hsHL hx)
    rw [← hyl, add_mul, hb i l hl, add_zero]
    exact hHr _ hy _
  rw [← mul_one z, ← hsum, Finset.mul_sum]
  exact H.sum_mem fun i _ => by rw [← mul_assoc]; exact hterm _ (rightClosed_socle _ hz _) i

/-- Under right ACCP the left socle is the sum of its minimal two-sided ideals. -/
theorem socle_eq_iSup_minimal (hfpf : P_79.left R) (hacc : P_88.right R) :
    Ring.socle R = ⨆ H : {H : Ideal R // MinimalBimodule H}, (H : Ideal R) := by
  classical
  have : Module.Finite R (Ring.socle R) :=
    Module.Finite.iff_fg.mpr (fg_socle_of_P_88_right hfpf hacc)
  have : IsSemisimpleModule R (Ring.socle R) := TauCeti.isSemisimpleModule_socle
  have : IsArtinian R (Ring.socle R) := by
    obtain ⟨n, S, e, hs⟩ :=
      IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R (Ring.socle R)
    let e' := e.trans (DFinsupp.linearEquivFunOnFintype (R := R))
    exact isArtinian_of_linearEquiv e'.symm
  let S : Ideal R := ⨆ H : {H : Ideal R // MinimalBimodule H}, (H : Ideal R)
  have hS : S ≤ Ring.socle R := iSup_le fun H => H.property.2.2.1
  have hSr : RightClosed S := rightClosed_iSup fun H => H.property.2.1
  refine (eq_socle_of_no_disjoint hfpf hS hSr fun K hKr hK hSK => ?_).symm
  by_contra hK0
  let X : Set (Submodule R (Ring.socle R)) :=
    {P | P ≠ ⊥ ∧ RightClosed (P.map (Ring.socle R).subtype) ∧
      P.map (Ring.socle R).subtype ≤ K}
  have hX : X.Nonempty := by
    refine ⟨Submodule.comap (Ring.socle R).subtype K, ?_⟩
    have hmap : (Submodule.comap (Ring.socle R).subtype K).map (Ring.socle R).subtype = K := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hK]
    refine ⟨fun h => hK0 (by rw [← hmap, h, Submodule.map_bot]), ?_, ?_⟩
    · rw [hmap]; exact hKr
    · rw [hmap]
  have hwf : WellFounded ((· < ·) : Submodule R (Ring.socle R) → _ → Prop) :=
    wellFounded_lt
  obtain ⟨P, hP, hmin⟩ := hwf.has_min X hX
  let H : Ideal R := P.map (Ring.socle R).subtype
  have hH0 : H ≠ ⊥ := by
    intro he
    apply hP.1
    apply le_bot_iff.mp
    apply (Submodule.map_le_map_iff_of_injective (Ring.socle R).injective_subtype P ⊥).mp
    rw [Submodule.map_bot]
    exact le_of_eq he
  have hHs : H ≤ Ring.socle R := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hminimal : MinimalBimodule H := by
    refine ⟨hH0, hP.2.1, hHs, fun A hAr hAH hA0 => ?_⟩
    let Q := Submodule.comap (Ring.socle R).subtype A
    have hQmap : Q.map (Ring.socle R).subtype = A := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hAH.trans hHs)]
    have hQP : Q ≤ P := by
      apply (Submodule.map_le_map_iff_of_injective (Ring.socle R).injective_subtype Q P).mp
      rw [hQmap]
      exact hAH
    have hQX : Q ∈ X := ⟨fun h => hA0 (by rw [← hQmap, h, Submodule.map_bot]),
      hQmap ▸ hAr, hQmap ▸ hAH.trans hP.2.2⟩
    rw [← hQmap, hQP.eq_of_not_lt (hmin Q hQX)]
  apply hH0
  apply le_bot_iff.mp
  rw [← hSK]
  exact le_inf (le_iSup (fun H : {H : Ideal R // MinimalBimodule H} => H.val) ⟨H, hminimal⟩) hP.2.2

/-- The FPF trace tests finitely many graphs at once using their images in an injective module. -/
theorem finite_graph_trace (hfpf : P_79.left R) {n : ℕ} (T : Ideal R)
    (F : Fin n → T →ₗ[R] R) :
    ∃ (m : ℕ) (a c : Fin m → R) (b d : Fin m → Fin n → R),
      ∑ i, (c i * a i + ∑ j, d i j * b i j) = 1 ∧
      ∀ i j (x : T), x.val * b i j = F j x * a i := by
  classical
  obtain ⟨E, _, _, j, hj⟩ := exists_isInjectiveHull (R := R) R
  choose L hL using fun k => hj.injective_module.out T.subtype T.injective_subtype (j ∘ₗ F k)
  let ψ : R × (Fin n → R) →ₗ[R] E :=
    (j.comp (LinearMap.fst R R (Fin n → R))) +
      ∑ k, (L k).comp ((LinearMap.proj k).comp (LinearMap.snd R R (Fin n → R)))
  let M := ψ.range
  have : Module.Finite R M := Module.Finite.of_surjective ψ.rangeRestrict ψ.surjective_rangeRestrict
  have hψ (x : R × (Fin n → R)) : ψ x = j x.1 + ∑ k, L k (x.2 k) := by simp [ψ]
  let ι := ψ.rangeRestrict.comp (LinearMap.inl R R (Fin n → R))
  have hι (x : R) : (ι x : E) = j x := by
    change ψ (x, 0) = j x
    simp [hψ]
  have : FaithfulSMul R M :=
    FPFDeltaStar.faithfulSMul_of_injective (show Function.Injective ι from
      fun x y h => hj.injective_map (by simpa only [hι] using (congrArg Subtype.val h)))
  obtain ⟨m, G, v, hv⟩ := ZornFPFSimpleInjective.exists_finite_trace hfpf M
  choose u hu using fun i => ψ.surjective_rangeRestrict (v i)
  let y (k : Fin n) : M := ψ.rangeRestrict (0, Pi.single k 1)
  have hy (k : Fin n) : (y k : E) = L k 1 := by
    change ψ (0, Pi.single k 1) = L k 1
    rw [hψ, map_zero, zero_add, Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      change L l (@Pi.single (Fin n) (fun _ => R) _ _ k 1 l) = 0
      rw [Pi.single_eq_of_ne hl, map_zero]
    · simp
  refine ⟨m, fun i => G i (ι 1), fun i => (u i).1, fun i k => G i (y k),
    fun i k => (u i).2 k, ?_, ?_⟩
  · refine Eq.trans ?_ hv
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : v i = (u i).1 • ι 1 + ∑ k, (u i).2 k • y k := by
      apply Subtype.ext
      change ((v i : M) : E) = (u i).1 • (ι 1 : E) + _
      rw [← hu i]
      change ψ (u i) = _
      rw [hψ, hι]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hy,
        ← map_smul, smul_eq_mul, mul_one]
    simp only [he, map_add, map_sum, map_smul, smul_eq_mul]
  · intro i k x
    have hr : x.val • y k = ι (F k x) := by
      apply Subtype.ext
      change x.val • (y k : E) = (ι (F k x) : E)
      rw [hy, hι, ← map_smul, smul_eq_mul, mul_one]
      exact hL k x
    rw [← smul_eq_mul, ← map_smul, hr]
    rw [show ι (F k x) = F k x • ι 1 by rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]

section Multiplicity

open MulOpposite

variable (σ : Ideal R)

local notation "D" => (Module.End R σ)ᵐᵒᵖ

variable {H : Ideal R}

private abbrev mult := homInto σ H

private def action (hH : RightClosed H) (r : R) :
    mult σ (H := H) →ₗ[D] mult σ (H := H) :=
  (rmul σ r).restrict fun _ hw x => hH _ (hw x) r

private theorem action_apply (hH : RightClosed H) (r : R)
    (w : mult σ (H := H)) (s : σ) : (action σ hH r w).val s = w.val s * r :=
  rmul_apply σ r w.val s

private theorem action_mul (hH : RightClosed H) (r s : R) (w : mult σ (H := H)) :
    action σ hH (r * s) w = action σ hH s (action σ hH r w) :=
  Subtype.ext (rmul_rmul σ r s w).symm

private theorem action_one (hH : RightClosed H) (w : mult σ (H := H)) :
    action σ hH 1 w = w :=
  Subtype.ext (rmul_one σ w)

variable [IsSimpleModule R σ]

private theorem orbit_span (hH : MinimalBimodule H) {w : mult σ (H := H)} (hw : w ≠ 0) :
    Submodule.span D (Set.range fun r : R => action σ hH.2.1 r w) = ⊤ := by
  let V := Submodule.span D (Set.range fun r : R => action σ hH.2.1 r w)
  let W := V.map (mult σ (H := H)).subtype
  have hW : IsInv σ W := by
    intro r g hg
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hg
    refine ⟨action σ hH.2.1 r v, ?_, rfl⟩
    change action σ hH.2.1 r v ∈ V
    have hmap : V.map (action σ hH.2.1 r) ≤ V := by
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a * r, action_mul σ hH.2.1 a r w⟩
    exact hmap (Submodule.mem_map_of_mem hv)
  have hH' : img σ W ≤ H := iSup_le fun g x hx => by
    obtain ⟨v, _, hval⟩ := Submodule.mem_map.mp g.property
    obtain ⟨s, rfl⟩ := hx
    exact show g.val s ∈ H from hval ▸ v.property s
  have hWrc : RightClosed (img σ W) := by
    intro x hx r
    induction hx using Submodule.iSup_induction' with
    | mem g y hy =>
        obtain ⟨s, rfl⟩ := hy
        exact Submodule.mem_iSup_of_mem ⟨_, hW r g g.property⟩ ⟨s, rmul_apply σ r g s⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  have hW0 : img σ W ≠ ⊥ := by
    intro he
    apply hw
    apply Subtype.ext
    ext x
    have hh : w.val x ∈ img σ W :=
      Submodule.mem_iSup_of_mem ⟨w, ⟨w, Submodule.subset_span ⟨1, action_one σ hH.2.1 w⟩, rfl⟩⟩
        (LinearMap.mem_range_self _ x)
    simpa [he] using hh
  have himg := hH.2.2.2 _ hWrc hH' hW0
  refine eq_top_iff.mpr fun g _ => ?_
  have hg : g.val ∈ W := mem_of_forall_mem_img fun x => by rw [himg]; exact g.property x
  obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hg
  exact (Subtype.ext he : v = g) ▸ hv

private theorem rank_one_trace (hfpf : P_79.left R) (hH : MinimalBimodule H)
    (φ : mult σ (H := H) →ₗ[D] D) (v : mult σ (H := H)) (hv : φ v = 1) :
    ∃ (n : ℕ) (a b : Fin n → R), (∑ i, a i * b i = 1) ∧
      ∀ i w, action σ hH.2.1 (b i) w = φ w • action σ hH.2.1 (b i) v := by
  let V := (LinearMap.ker φ).map (mult σ (H := H)).subtype
  let L := img σ V
  have hcore : ∀ x : R, (∀ r, x * r ∈ L) → x = 0 := by
    intro x hx
    by_contra hx0
    have hc : core L ≠ ⊥ := by
      intro he
      have hh : x ∈ core L := hx
      exact hx0 (by simpa [he] using hh)
    have hLH : L ≤ H := iSup_le fun g _ h => by
      obtain ⟨w, _, he⟩ := Submodule.mem_map.mp g.property
      obtain ⟨s, rfl⟩ := h
      exact show g.val s ∈ H from he ▸ w.property s
    have he := hH.2.2.2 _ (rightClosed_core L) ((core_le L).trans hLH) hc
    have hvV : v.val ∈ V := mem_of_forall_mem_img fun x => core_le L (by rw [he]; exact v.property x)
    obtain ⟨w, hw, hew⟩ := Submodule.mem_map.mp hvV
    have hzero : φ v = 0 := (Subtype.ext hew : w = v) ▸ hw
    exact one_ne_zero (hv ▸ hzero)
  obtain ⟨n, a, b, hb, hsum⟩ := exists_one_eq_sum hfpf L hcore
  refine ⟨n, a, b, hsum, fun i w => ?_⟩
  have hker : w - φ w • v ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub φ w (φ w • v), map_smul, hv, smul_eq_mul, mul_one, sub_self]
  have hmem : (w - φ w • v).val ∈ V := ⟨_, hker, rfl⟩
  have hzero : action σ hH.2.1 (b i) (w - φ w • v) = 0 := by
    apply Subtype.ext
    ext x
    rw [action_apply]
    exact hb i _ (Submodule.mem_iSup_of_mem ⟨_, hmem⟩ (LinearMap.mem_range_self _ x))
  rw [map_sub (action σ hH.2.1 (b i)) w (φ w • v), map_smul, sub_eq_zero] at hzero
  exact hzero

private theorem exists_action_of_acc (hacc : P_88.right R) (hH : RightClosed H)
    (v : ℕ → mult σ (H := H)) (r : ℕ → R)
    (hstep : ∀ n, action σ hH (r n) (v (n + 1)) = v n) :
    ∃ n r, action σ hH r (v n) = v (n + 1) := by
  have := IsSimpleModule.nontrivial R σ
  obtain ⟨x, hx⟩ := exists_ne (0 : σ)
  let I (n : ℕ) : {K : Ideal Rᵐᵒᵖ // K.IsPrincipal} :=
    ⟨Ideal.span {op ((v n).val x)}, ⟨⟨_, rfl⟩⟩⟩
  have hmono : Monotone I := by
    refine monotone_nat_of_le_succ fun n => ?_
    change Ideal.span {op ((v n).val x)} ≤ Ideal.span {op ((v (n + 1)).val x)}
    refine (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨op (r n), ?_⟩)
    rw [← op_mul, ← action_apply σ hH, hstep]
  obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp hacc) ⟨I, hmono⟩
  have he : (I n).val = (I (n + 1)).val := congrArg Subtype.val (hn (n + 1) (by omega))
  obtain ⟨b, hb⟩ := (Ideal.mem_span_singleton').mp
    (show op ((v (n + 1)).val x) ∈ (I n).val by rw [he]; exact Ideal.mem_span_singleton_self _)
  have heq : (action σ hH b.unop (v n)).val x = (v (n + 1)).val x :=
    (action_apply σ hH _ _ _).trans (congrArg unop hb)
  refine ⟨n, b.unop, ?_⟩
  apply Subtype.ext
  ext y
  obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hx y
  exact (map_smul _ a x).trans (heq ▸ (map_smul _ a x).symm)

private theorem action_inverse_scalar (hacc : P_88.right R) (hH : RightClosed H)
    {v : mult σ (H := H)} {a : R} {d : D} (hd : d ≠ 0)
    (ha : action σ hH a v = d • v) :
    ∃ r, action σ hH r v = d⁻¹ • v := by
  let w (n : ℕ) := d⁻¹ ^ n • v
  obtain ⟨n, r, hr⟩ := exists_action_of_acc σ hacc hH w (fun _ => a) fun n => by
    change action σ hH a (d⁻¹ ^ (n + 1) • v) = d⁻¹ ^ n • v
    rw [map_smul, ha, smul_smul, pow_succ, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  refine ⟨r, ?_⟩
  change action σ hH r (d⁻¹ ^ n • v) = d⁻¹ ^ (n + 1) • v at hr
  rw [map_smul, pow_succ, ← smul_smul] at hr
  exact smul_right_injective _ (pow_ne_zero _ (inv_ne_zero hd)) hr

private theorem exists_projection (hfpf : P_79.left R) (hacc : P_88.right R)
    (hH : MinimalBimodule H) {v : mult σ (H := H)} (hv : v ≠ 0) :
    ∃ (φ : mult σ (H := H) →ₗ[D] D) (v₀ : mult σ (H := H)) (e : R),
      φ v₀ = 1 ∧ ∀ w, action σ hH.2.1 e w = φ w • v₀ := by
  classical
  have hvb : v ∉ (⊥ : Submodule D (mult σ (H := H))) :=
    fun h => hv ((Submodule.mem_bot D).mp h)
  let B : Submodule D (mult σ (H := H)) := ⊥
  let z : B →ₗ[D] D := 0
  have hvB : v ∉ B := hvb
  obtain ⟨φ, -, hvφ⟩ :=
    @LinearMap.exists_extend_of_notMem D (mult σ (H := H)) D
      inferInstance inferInstance inferInstance inferInstance inferInstance B v z hvB 1
  obtain ⟨n, a, b, hab, hb⟩ := rank_one_trace σ hfpf hH φ v hvφ
  have hsum : v = ∑ i, φ (action σ hH.2.1 (a i) v) • action σ hH.2.1 (b i) v := by
    apply Subtype.ext
    ext x
    conv_lhs => rw [← mul_one (v.val x), ← hab, Finset.mul_sum]
    simp only [Submodule.coe_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := congrArg (fun w : mult σ (H := H) => w.val x)
      ((action_mul σ hH.2.1 (a i) (b i) v).trans (hb i _))
    exact (action_apply σ hH.2.1 _ _ _).symm.trans he
  obtain ⟨i, hi⟩ : ∃ i, φ (action σ hH.2.1 (b i) v) ≠ 0 := by
    by_contra he
    push Not at he
    have hvv := congrArg φ hsum
    rw [hvφ, map_sum] at hvv
    simp [he] at hvv
  let w := action σ hH.2.1 (b i) v
  let d := φ w
  have ha : action σ hH.2.1 (b i) w = d • w := hb i w
  obtain ⟨r, hr⟩ := action_inverse_scalar σ hacc hH.2.1 hi ha
  refine ⟨φ, d⁻¹ • w, b i * r, ?_, fun u => ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hi]
  · rw [action_mul, hb, map_smul, hr]

omit [IsSimpleModule R σ] in
private theorem img_mult_eq (hH : MinimalBimodule H) {w : mult σ (H := H)} (hw : w ≠ 0) :
    img σ (mult σ (H := H)) = H := by
  have hle : img σ (mult σ (H := H)) ≤ H := iSup_le fun g x hx => by
    obtain ⟨s, rfl⟩ := hx
    exact g.property s
  have hrc : RightClosed (img σ (mult σ (H := H))) := by
    intro x hx r
    induction hx using Submodule.iSup_induction' with
    | mem g y hy =>
        obtain ⟨s, rfl⟩ := hy
        exact Submodule.mem_iSup_of_mem (action σ hH.2.1 r g) ⟨s, action_apply σ hH.2.1 r g s⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  refine hH.2.2.2 _ hrc hle fun he => hw (Subtype.ext ?_)
  ext x
  have hx : w.val x ∈ img σ (mult σ (H := H)) :=
    Submodule.mem_iSup_of_mem w (LinearMap.mem_range_self w.val x)
  simpa [he] using hx

private theorem exists_action_lift (hH : MinimalBimodule H) {w : mult σ (H := H)} (hw : w ≠ 0)
    {n : ℕ} (u : Fin n → mult σ (H := H))
    (hu : ∀ g : mult σ (H := H), g ∈ Submodule.span D (Set.range u))
    (A : mult σ (H := H) →ₗ[D] mult σ (H := H)) :
    ∃ G : H →ₗ[R] R, ∀ g : mult σ (H := H), ∀ s : σ, G ⟨g.val s, g.property s⟩ = (A g).val s := by
  let sumHom (t : Fin n → mult σ (H := H)) : (Fin n → σ) →ₗ[R] R :=
    ∑ i, (t i).val.comp (LinearMap.proj i)
  have hsumHom (t : Fin n → mult σ (H := H)) (z : Fin n → σ) :
      sumHom t z = ∑ i, (t i).val (z i) := by simp [sumHom]
  let q := (sumHom u).codRestrict H fun z => by
    rw [hsumHom]
    exact H.sum_mem fun i _ => (u i).property _
  have hq : Function.Surjective q := by
    intro y
    have hrange : ∀ g : mult σ (H := H), ∀ s : σ, g.val s ∈ LinearMap.range (sumHom u) := by
      intro g
      have hh := hu g
      induction hh using Submodule.span_induction with
      | mem g hg =>
          obtain ⟨i, rfl⟩ := hg
          intro s
          refine ⟨Pi.single i s, ?_⟩
          rw [hsumHom, Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            rw [Pi.single_eq_of_ne hj, map_zero]
          · simp
      | zero => simp
      | add x y _ _ hx hy =>
          exact fun s => add_mem (hx s) (hy s)
      | smul a x _ hx => exact fun s => hx (a.unop s)
    have hle : H ≤ LinearMap.range (sumHom u) := by
      rw [← img_mult_eq σ hH hw]
      refine iSup_le fun g y hy => ?_
      obtain ⟨s, rfl⟩ := hy
      exact hrange g s
    obtain ⟨z, hz⟩ := hle y.property
    exact ⟨z, Subtype.ext hz⟩
  obtain ⟨l, hl⟩ := exists_section q hq
  refine ⟨(sumHom fun i => A (u i)).comp l, fun g s => ?_⟩
  let gc := g.val.codRestrict H g.property
  let δ (i : Fin n) : Module.End R σ := (LinearMap.proj i).comp (l.comp gc)
  have he : g = ∑ i, op (δ i) • u i := by
    apply Subtype.ext
    ext x
    have hh := congrArg Subtype.val (hl (gc x))
    change sumHom u (l (gc x)) = g.val x at hh
    rw [hsumHom] at hh
    simpa only [Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_smul, op_smul_apply, unop_op, δ, LinearMap.comp_apply, LinearMap.proj_apply] using hh.symm
  have ha := congrArg (fun v : mult σ (H := H) => v.val s) (congrArg A he)
  rw [map_sum] at ha
  simp only [map_smul, Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_smul, op_smul_apply,
    unop_op] at ha
  change sumHom (fun i => A (u i)) (l (gc s)) = _
  rw [hsumHom]
  exact ha.symm

omit [IsSimpleModule R σ] in
private theorem span_of_rank_one_trace {v : mult σ (H := H)}
    {φ : mult σ (H := H) →ₗ[D] D} {n : ℕ} (a b : Fin n → R)
    (hH : RightClosed H) (hab : ∑ i, a i * b i = 1)
    (hb : ∀ i w, action σ hH (b i) w = φ w • action σ hH (b i) v) :
    ∀ w : mult σ (H := H), w ∈ Submodule.span D (Set.range fun i => action σ hH (b i) v) := by
  intro w
  have he : w = ∑ i, φ (action σ hH (a i) w) • action σ hH (b i) v := by
    apply Subtype.ext
    ext x
    conv_lhs => rw [← mul_one (w.val x), ← hab, Finset.mul_sum]
    simp only [Submodule.coe_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := congrArg (fun w : mult σ (H := H) => w.val x)
      ((action_mul σ hH (a i) (b i) w).trans (hb i _))
    exact (action_apply σ hH _ _ _).symm.trans he
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [IsSimpleModule R σ] in
private theorem trace_not_all_zero (hH : RightClosed H)
    {w : mult σ (H := H)} (hw : w ≠ 0) {m n : ℕ}
    (a c : Fin m → R) (b d : Fin m → Fin n → R)
    (htrace : ∑ i, (c i * a i + ∑ j, d i j * b i j) = 1)
    (ha : ∀ i v, action σ hH (a i) v = 0)
    (hb : ∀ i j v, action σ hH (b i j) v = 0) : False := by
  apply hw
  apply Subtype.ext
  ext x
  conv_lhs => rw [← mul_one (w.val x), ← htrace, Finset.mul_sum]
  change _ = (0 : R)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_add, Finset.mul_sum, ← mul_assoc, ← action_apply σ hH, ← action_apply σ hH, ha]
  change 0 + _ = 0
  rw [zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_assoc, ← action_apply σ hH, ← action_apply σ hH, hb]
  rfl

private theorem all_corner_scalars (hfpf : P_79.left R) (hacc : P_88.right R)
    (hH : MinimalBimodule H) {φ : mult σ (H := H) →ₗ[D] D} {v : mult σ (H := H)}
    (hv : φ v = 1) {e : R} (he : ∀ w, action σ hH.2.1 e w = φ w • v) :
    ∀ δ : D, ∃ r : R, φ (action σ hH.2.1 r v) = δ := by
  classical
  let act := action σ hH.2.1
  let C : Set D := Set.range fun r : R => φ (act r v)
  have hv0 : v ≠ 0 := by intro hva; simp [hva] at hv
  have hCmul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ C := by
    rintro x ⟨r, rfl⟩ y ⟨s, rfl⟩
    refine ⟨r * e * s, ?_⟩
    change φ (action σ hH.2.1 (r * e * s) v) = _
    rw [action_mul, action_mul, he, map_smul, map_smul, smul_eq_mul]
  have hCinv : ∀ x ∈ C, x ≠ 0 → x⁻¹ ∈ C := by
    rintro x ⟨r, rfl⟩ hx
    have hr : act (r * e) v = φ (act r v) • v := by
      change action σ hH.2.1 (r * e) v = _
      rw [action_mul, he]
    obtain ⟨s, hs⟩ := action_inverse_scalar σ hacc hH.2.1 hx hr
    refine ⟨s, ?_⟩
    change φ (action σ hH.2.1 s v) = _
    rw [hs, map_smul, hv, smul_eq_mul, mul_one]
  intro δ
  by_contra hn
  have hnC : δ ∉ C := hn
  obtain ⟨n, α, β, hsum, hβ⟩ := rank_one_trace σ hfpf hH φ v hv
  let u (j : Fin n) := act (β j) v
  have hu := span_of_rank_one_trace σ α β hH.2.1 hsum hβ
  let A (j : Fin n) : mult σ (H := H) →ₗ[D] mult σ (H := H) :=
    (LinearMap.toSpanSingleton D _ (δ • u j)).comp φ
  choose F hF using fun j => exists_action_lift σ hH hv0 u hu (A j)
  obtain ⟨m, a, c, b, d, htrace, hrel⟩ := finite_graph_trace hfpf H F
  have hrel' (i : Fin m) (j : Fin n) (w : mult σ (H := H)) :
      act (b i j) w = act (a i) (A j w) := by
    apply Subtype.ext
    ext x
    have hx := hrel i j ⟨w.val x, w.property x⟩
    rw [hF] at hx
    exact (action_apply σ hH.2.1 _ _ _).trans (hx.trans (action_apply σ hH.2.1 _ _ _).symm)
  have hAu (j : Fin n) : A j v = δ • u j := by simp [A, hv]
  have hkill (i : Fin m) (j : Fin n) : act (a i) (u j) = 0 := by
    by_contra hnz
    have horb := orbit_span σ hH hnz
    obtain ⟨r, hr⟩ : ∃ r : R, φ (act r (act (a i) (u j))) ≠ 0 := by
      by_contra hh
      push Not at hh
      have hker : Submodule.span D (Set.range fun r : R => act r (act (a i) (u j))) ≤
          LinearMap.ker φ := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hh r)
      rw [horb] at hker
      have : φ v = 0 := hker (Submodule.mem_top : v ∈ ⊤)
      exact one_ne_zero (hv ▸ this)
    let z := φ (act r (act (a i) (u j)))
    have hz : z ∈ C := ⟨β j * a i * r, by
      change φ (action σ hH.2.1 (β j * a i * r) v) = _
      rw [action_mul, action_mul]⟩
    have hδz : δ * z ∈ C := ⟨b i j * r, by
      change φ (action σ hH.2.1 (b i j * r) v) = _
      rw [action_mul, hrel' i j v, hAu]
      change φ (act r (act (a i) (δ • u j))) = _
      rw [map_smul, map_smul, map_smul, smul_eq_mul]⟩
    apply hnC
    have := hCmul _ hδz _ (hCinv _ hz hr)
    rwa [mul_assoc, mul_inv_cancel₀ hr, mul_one] at this
  have ha (i : Fin m) (w : mult σ (H := H)) : act (a i) w = 0 := by
    have hle : Submodule.span D (Set.range u) ≤ LinearMap.ker (act (a i)) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hkill i j)
    exact hle (hu w)
  exact trace_not_all_zero σ hH.2.1 hv0 a c b d htrace ha fun i j w => (hrel' i j w).trans (ha i _)

private theorem transitive_of_projection (hfpf : P_79.left R) (hacc : P_88.right R)
    (hH : MinimalBimodule H) {φ : mult σ (H := H) →ₗ[D] D} {v : mult σ (H := H)}
    (hv : φ v = 1) {e : R} (he : ∀ w, action σ hH.2.1 e w = φ w • v)
    {w : mult σ (H := H)} (hw : w ≠ 0) (z : mult σ (H := H)) :
    ∃ r, action σ hH.2.1 r w = z := by
  let act := action σ hH.2.1
  have hv0 : v ≠ 0 := by intro hva; simp [hva] at hv
  have hsc (δ : D) : ∃ r, act r v = δ • v := by
    obtain ⟨r, hr⟩ := all_corner_scalars σ hfpf hacc hH hv he δ
    refine ⟨r * e, ?_⟩
    change action σ hH.2.1 (r * e) v = _
    rw [action_mul, he, hr]
  have hs : ∃ r : R, act r w = v := by
    have horb := orbit_span σ hH hw
    obtain ⟨r, hr⟩ : ∃ r : R, φ (act r w) ≠ 0 := by
      by_contra hh
      push Not at hh
      have hl : Submodule.span D (Set.range fun r : R => act r w) ≤ LinearMap.ker φ :=
        Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hh r)
      rw [horb] at hl
      have : φ v = 0 := hl (Submodule.mem_top : v ∈ ⊤)
      exact one_ne_zero (hv ▸ this)
    obtain ⟨s, hs⟩ := hsc ((φ (act r w))⁻¹)
    refine ⟨r * e * s, ?_⟩
    change action σ hH.2.1 (r * e * s) w = _
    rw [action_mul, action_mul, he, map_smul, hs, smul_smul, mul_inv_cancel₀ hr, one_smul]
  obtain ⟨r, hr⟩ := hs
  have hz : z ∈ Submodule.span D (Set.range fun t : R => act t v) :=
    (orbit_span σ hH hv0).symm ▸ Submodule.mem_top
  suffices ∃ t, act t v = z by
    obtain ⟨t, ht⟩ := this
    refine ⟨r * t, ?_⟩
    rw [action_mul, hr, ht]
  induction hz using Submodule.span_induction with
  | mem z hz => exact hz
  | zero => exact ⟨0, Subtype.ext (by ext x; rw [action_apply, mul_zero]; rfl)⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [← ha, ← hb]
      apply Subtype.ext
      ext t
      simp only [Submodule.coe_add, LinearMap.add_apply, act, action_apply, mul_add]
  | smul d x _ hx =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hsc d
      refine ⟨b * a, ?_⟩
      rw [action_mul, hb, map_smul, ha]

open IdealHomExtension in
theorem extends_into_minimal_bimodule (hfpf : P_79.left R) (hacc : P_88.right R)
    (hH : MinimalBimodule H) {T : Ideal R} (f : T →ₗ[R] σ) (g : σ →ₗ[R] R)
    (hg : ∀ s, g s ∈ H) : Extends (g.comp f) := by
  classical
  by_cases hg0 : g = 0
  · exact ⟨0, fun x hx => by simp [hg0]⟩
  let w : mult σ (H := H) := ⟨g, hg⟩
  have hw : w ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  obtain ⟨φ, v, e, hv, he⟩ := exists_projection σ hfpf hacc hH hw
  obtain ⟨n, α, β, hsum, hβ⟩ := rank_one_trace σ hfpf hH φ v hv
  let act := action σ hH.2.1
  let u (j : Fin n) := act (β j) v
  have hu := span_of_rank_one_trace σ α β hH.2.1 hsum hβ
  obtain ⟨L, _, hTL, hSL⟩ := exists_compl_in_socle T
  let addMap := T.subtype.coprod L.subtype
  have hinj : Function.Injective addMap := by
    apply LinearMap.ker_eq_bot.mp
    apply (LinearMap.ker_eq_bot' (f := addMap)).mpr
    intro p hp
    have hh : (p.1 : R) = -(p.2 : R) := eq_neg_of_add_eq_zero_left hp
    have hm : (p.1 : R) ∈ T ⊓ L :=
      ⟨p.1.property, hh ▸ L.neg_mem p.2.property⟩
    rw [hTL, Submodule.mem_bot] at hm
    have hm' : (p.2 : R) = 0 := by
      rw [hm, eq_comm, neg_eq_zero] at hh
      exact hh
    exact Prod.ext (Subtype.ext hm) (Subtype.ext hm')
  have haddRange : addMap.range = T ⊔ L := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  let q := LinearEquiv.ofInjective addMap hinj
  let p := (LinearEquiv.ofEq _ _ haddRange).symm.trans q.symm
  let f' := f.comp ((LinearMap.fst R T L).comp p.toLinearMap)
  have hf' (x : T) : f' (Submodule.inclusion (show T ≤ T ⊔ L from le_sup_left) x) = f x := by
    have hpx : p (Submodule.inclusion (show T ≤ T ⊔ L from le_sup_left) x) = (x, 0) := by
      apply p.symm.injective
      rw [p.symm_apply_apply]
      apply Subtype.ext
      change x.val = x.val + 0
      rw [add_zero]
    change f (p _).1 = _
    rw [hpx]
  obtain ⟨m, a, c, b, d, htrace, hrel⟩ :=
    finite_graph_trace hfpf (T ⊔ L) (fun j => (u j).val.comp f')
  by_contra hn
  have hkill (i : Fin m) (j : Fin n) : act (a i) (u j) = 0 := by
    by_contra hz
    obtain ⟨r, hr⟩ := transitive_of_projection σ hfpf hacc hH hv he hz w
    apply hn
    refine ⟨LinearMap.mulRight R (b i j * r), fun x hx => ?_⟩
    have ht := hrel i j (Submodule.inclusion (show T ≤ T ⊔ L from le_sup_left) ⟨x, hx⟩)
    change x * b i j = (u j).val (f' (Submodule.inclusion
      (show T ≤ T ⊔ L from le_sup_left) ⟨x, hx⟩)) * a i at ht
    rw [hf'] at ht
    change x * (b i j * r) = w.val (f ⟨x, hx⟩)
    rw [← mul_assoc, ht, ← action_apply σ hH.2.1, ← action_apply σ hH.2.1, hr]
  have ha (i : Fin m) (z : mult σ (H := H)) : act (a i) z = 0 := by
    have hle : Submodule.span D (Set.range u) ≤ LinearMap.ker (act (a i)) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hkill i j)
    exact hle (hu z)
  have hb (i : Fin m) (j : Fin n) (z : mult σ (H := H)) : act (b i j) z = 0 := by
    apply Subtype.ext
    ext x
    have hh : z.val x ∈ T ⊔ L := hSL (hH.2.2.1 (z.property x))
    have ht := hrel i j ⟨z.val x, hh⟩
    change z.val x * b i j = (u j).val (f' ⟨z.val x, hh⟩) * a i at ht
    rw [← action_apply σ hH.2.1 (a i) (u j)] at ht
    change z.val x * b i j = (act (a i) (u j)).val _ at ht
    rw [ha] at ht
    exact (action_apply σ hH.2.1 _ _ _).trans ht
  exact trace_not_all_zero σ hH.2.1 hw a c b d htrace ha hb

end Multiplicity

end DartLean.FPFSocleACCP

namespace DartLean

open FPFSocleACCP IdealHomExtension

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101778 : P_79.left R ∧ P_88.right R → P_107.left R := by
  classical
  rintro ⟨hfpf, hacc⟩ T f hs
  let σ : Ideal R := f.range
  have : IsSimpleModule R σ := hs
  have hσ : σ ≤ Ring.socle R := TauCeti.le_socle hs
  have := IsSimpleModule.nontrivial R σ
  obtain ⟨x, hx⟩ := exists_ne (0 : σ)
  let H := {H : Ideal R // MinimalBimodule H}
  have hh : x.val ∈ ⨆ h : H, (h : Ideal R) := socle_eq_iSup_minimal hfpf hacc ▸ hσ x.property
  obtain ⟨S, hS⟩ := Submodule.mem_iSup_iff_exists_finset.mp hh
  let K : Ideal R := ⨆ i : S, ((i.val : H) : Ideal R)
  have hxK : x.val ∈ K := by
    simpa [K, iSup_subtype'] using hS
  have hσK : σ ≤ K := by
    intro y hy
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hx (⟨y, hy⟩ : σ)
    have he : r * x.val = y := congrArg Subtype.val hr
    rw [← he]
    exact K.smul_mem r hxK
  let Q : Type u := ∀ i : S, (((i.val : H) : Ideal R) : Type u)
  have hss (i : S) : IsSemisimpleModule R (((i.val : H) : Ideal R) : Type u) :=
    TauCeti.le_socle_iff_isSemisimpleModule.mp i.val.property.2.2.1
  have : IsSemisimpleModule R Q := inferInstanceAs (IsSemisimpleModule R (∀ i : S, (((i.val : H) : Ideal R) : Type u)))
  let sumHom : Q →ₗ[R] R := ∑ i : S, (Submodule.subtype ((i.val : H) : Ideal R)).comp (LinearMap.proj i)
  have hsum (z : Q) : sumHom z = ∑ i : S, (z i : R) := by
    rw [show sumHom z = _ from LinearMap.sum_apply _ _ _]
    exact Finset.sum_congr rfl fun _ _ => rfl
  let q := sumHom.codRestrict K fun z => by
    rw [hsum]
    exact K.sum_mem fun i _ => Submodule.mem_iSup_of_mem i (z i).property
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨z, hz⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp
      (show y.val ∈ ⨆ i ∈ S, (i : Ideal R) by simpa only [K, iSup_subtype'] using y.property)
    refine ⟨fun i => z i, Subtype.ext ?_⟩
    rw [show (q (fun i => z i) : R) = sumHom (fun i => z i) from rfl, hsum]
    exact (Finset.sum_coe_sort S (fun i => (z i : R))).trans hz
  obtain ⟨s, hs⟩ := FPFSocle.exists_section q hq
  let g (i : S) : σ →ₗ[R] R := (Submodule.subtype ((i.val : H) : Ideal R)).comp
    ((LinearMap.proj i).comp (s.comp (Submodule.inclusion hσK)))
  choose G hG using fun i => extends_into_minimal_bimodule σ hfpf hacc i.val.property
    f.rangeRestrict (g i) (fun x => (s (Submodule.inclusion hσK x) i).property)
  refine ⟨∑ i : S, G i, fun x hx => ?_⟩
  rw [LinearMap.sum_apply]
  have he (i : S) : G i x = g i (f.rangeRestrict ⟨x, hx⟩) := hG i x hx
  simp_rw [he]
  have hq' := congrArg Subtype.val (hs (Submodule.inclusion hσK (f.rangeRestrict ⟨x, hx⟩)))
  change sumHom (s (Submodule.inclusion hσK (f.rangeRestrict ⟨x, hx⟩))) = f ⟨x, hx⟩ at hq'
  rw [hsum] at hq'
  exact hq'

theorem T_101778_right : P_79.right R ∧ P_88.left R → P_107.right R :=
  fun ⟨hfpf, hacc⟩ => T_101778 (R := Rᵐᵒᵖ) ⟨hfpf, (RingProperty.left_iff_right_op R).mp hacc⟩

end DartLean
