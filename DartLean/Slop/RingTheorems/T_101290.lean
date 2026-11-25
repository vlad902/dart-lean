module

public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import Mathlib.Order.TeichmullerTukey
public import Mathlib.RingTheory.Length

@[expose] public section

/-!
# Right linear compactness and left semi-Noetherianity imply left ACCP

For an ascending chain of principal left ideals with union L, the images in L / J(R)L
have length bounded by the length of R / J(R), so some stage Ra satisfies L ≤ Ra + J(R)L.
Express each x ∈ L as bₓ a + ∑ⱼ Aₓⱼ yⱼ with Aₓⱼ ∈ J(R). Every finite subsystem of the
coefficient equations cₓ - ∑ⱼ Aₓⱼ cⱼ = bₓ is soluble because the relevant finite matrix
1 - A is a unit. Right linear compactness gives one solution to all coefficient equations.
The errors x - cₓ a generate a left ideal W with W = J(R)W, which is zero by
semi-Noetherianity. Thus L = Ra and the chain stabilizes.
-/

namespace DartLean

/-- A linearly compact module solves every finitely solvable system of affine linear equations
of finite support. Enlarge the system to a maximal finitely solvable system and use compactness
to pin each coordinate. -/
private theorem solve_finite_support_system {S M ι κ : Type*} [Ring S] [AddCommGroup M]
    [Module S M] (h : IsLinearlyCompact S M) (a : κ → (ι → M) →ₗ[S] M) (b : κ → M)
    (supp : κ → Finset ι)
    (hsupp : ∀ k x y, (∀ i ∈ supp k, x i = y i) → a k x = a k y)
    (hfin : ∀ s : Finset κ, ∃ x, ∀ k ∈ s, a k x = b k) :
    ∃ x, ∀ k, a k x = b k := by
  classical
  let C := ((ι → M) →ₗ[S] M) × M
  let F : Set (Set C) := {E | ∀ t : Finset C, (↑t : Set C) ⊆ E →
    ∃ x, ∀ q ∈ t, q.1 x = q.2}
  have hF : Order.IsOfFiniteCharacter F := by
    intro E
    constructor
    · exact fun hE E' hsub _ t ht => hE t (ht.trans hsub)
    · intro hE t ht
      exact hE t ht t.finite_toSet t (fun _ ht => ht)
  have hbase : Set.range (fun k => (a k, b k)) ∈ F := by
    intro t ht
    let kOf (q : {q : C // q ∈ t}) : κ := (ht q.property).choose
    obtain ⟨x, hx⟩ := hfin (t.attach.image kOf)
    refine ⟨x, fun q hq => ?_⟩
    have hm : kOf ⟨q, hq⟩ ∈ t.attach.image kOf :=
      Finset.mem_image_of_mem _ (Finset.mem_attach t ⟨q, hq⟩)
    have heq : (a (kOf ⟨q, hq⟩), b (kOf ⟨q, hq⟩)) = q := (ht hq).choose_spec
    calc
      q.1 x = a (kOf ⟨q, hq⟩) x := (congrArg (fun p : C => p.1 x) heq).symm
      _ = b (kOf ⟨q, hq⟩) := hx _ hm
      _ = q.2 := congrArg Prod.snd heq
  obtain ⟨E, hEbase, hE⟩ := hF.exists_maximal hbase
  have hcoord (i : ι) : ∃ z, (LinearMap.proj i, z) ∈ E := by
    let Ts := {t : Finset C // (↑t : Set C) ⊆ E}
    choose x hx using fun t : Ts => hE.1 t.val t.property
    let K (t : Ts) := ⨅ q ∈ t.val, LinearMap.ker q.1
    have hK (t : Ts) (y : ι → M) : y ∈ K t ↔ ∀ q ∈ t.val, q.1 y = 0 := by
      simp [K, Submodule.mem_iInf]
    let e : (ι → M) →ₗ[S] M := LinearMap.proj i
    have hex : ∃ z, ∀ t : Ts, z - e (x t) ∈ (K t).map e := by
      refine h.system (fun t => (K t).map e) (fun t => e (x t)) fun U => ?_
      let t : Ts := ⟨U.biUnion Subtype.val, fun q hq => by
        obtain ⟨t', _, hq'⟩ := Finset.mem_biUnion.mp hq
        exact t'.property hq'⟩
      refine ⟨e (x t), fun t' ht' => ⟨x t - x t', (hK t' _).2 (fun q hq => ?_), map_sub _ _ _⟩⟩
      rw [map_sub, hx t q (Finset.mem_biUnion.mpr ⟨t', ht', hq⟩), hx t' q hq, sub_self]
    obtain ⟨z, hz⟩ := hex
    let q₀ : C := (e, z)
    have hnew : insert q₀ E ∈ F := by
      intro t ht
      let t' : Ts := ⟨t.erase q₀, fun q hq => by
        exact (Set.mem_insert_iff.mp (ht (Finset.mem_of_mem_erase hq))).resolve_left
          (Finset.ne_of_mem_erase hq)⟩
      obtain ⟨y, hy, hye⟩ := hz t'
      refine ⟨y + x t', fun q hq => ?_⟩
      by_cases hq₀ : q = q₀
      · subst q
        change e (y + x t') = z
        rw [map_add, hye, sub_add_cancel]
      · rw [map_add, (hK t' y).1 hy q (Finset.mem_erase.mpr ⟨hq₀, hq⟩), zero_add]
        exact hx t' q (Finset.mem_erase.mpr ⟨hq₀, hq⟩)
    exact ⟨z, hE.2 hnew (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  choose x hx using hcoord
  refine ⟨x, fun k => ?_⟩
  let q (i : ι) : C := (LinearMap.proj i, x i)
  let t : Finset C := insert (a k, b k) ((supp k).image q)
  have ht : (↑t : Set C) ⊆ E := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hEbase (Set.mem_range_self k)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp'
      exact hx i
  obtain ⟨y, hy⟩ := hE.1 t ht
  rw [hsupp k x y fun i hi => (hy (q i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hi))).symm]
  exact hy (a k, b k) (Finset.mem_insert_self _ _)

open scoped Matrix
open MulOpposite

private theorem solve_radical_system {R ι : Type*} [Ring R]
    (h : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ) (A : ι → ι →₀ R) (b : ι → R)
    (hA : ∀ i j, A i j ∈ Ring.jacobson R) :
    ∃ c : ι → R, ∀ i, c i - (A i).sum (fun j a => a * c j) = b i := by
  classical
  let f (i : ι) : (ι → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    LinearMap.proj i - ∑ j ∈ (A i).support, (LinearMap.mulRight Rᵐᵒᵖ (op (A i j))).comp (LinearMap.proj j)
  have hf (i : ι) (c : ι → R) : f i (fun j => op (c j)) =
      op (c i - (A i).sum (fun j a => a * c j)) := by
    simp [f, Finsupp.sum, MulOpposite.op_mul, LinearMap.mulRight_apply]
  have hsupp (i : ι) (x y : ι → Rᵐᵒᵖ)
      (heq : ∀ j ∈ insert i (A i).support, x j = y j) : f i x = f i y := by
    simp only [f, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [heq i (Finset.mem_insert_self _ _)]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [heq j (Finset.mem_insert_of_mem hj)]
  have hfin (s : Finset ι) : ∃ c : ι → Rᵐᵒᵖ, ∀ i ∈ s, f i c = op (b i) := by
    let B : Matrix s s R := fun i j => A i.val j.val
    have hB : B ∈ Ring.jacobson (Matrix s s R) := by
      rw [ring_jacobson_matrix, Ideal.mem_matrix]
      exact fun i j => hA i.val j.val
    have hU : IsUnit (1 - B) := by
      simpa [sub_eq_add_neg] using
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hB) (-1)
    obtain ⟨u, hu⟩ := hU
    let d : s → R := (↑(u⁻¹) : Matrix s s R) *ᵥ fun i => b i.val
    have hd : (1 - B) *ᵥ d = fun i => b i.val := by
      dsimp [d]
      rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
    let c (i : ι) : R := if hi : i ∈ s then d ⟨i, hi⟩ else 0
    refine ⟨fun i => op (c i), fun i hi => ?_⟩
    rw [hf, op_inj]
    have hsum : (A i).sum (fun j a => a * c j) = (B *ᵥ d) ⟨i, hi⟩ := by
      rw [Matrix.mulVec, dotProduct]
      have hext : ∀ j : s, B ⟨i, hi⟩ j * d j = A i (j : ι) * c j := by
        intro j
        simp [B, c, j.property]
      simp_rw [hext]
      rw [Finset.sum_coe_sort s (fun j => A i j * c j)]
      change (∑ j ∈ (A i).support, A i j * c j) = ∑ j ∈ s, A i j * c j
      calc
        _ = ∑ j ∈ (A i).support ∪ s, A i j * c j := by
          exact Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun j _ hj => by
            rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
        _ = _ := by
          symm
          exact Finset.sum_subset (Finset.subset_union_right (s₁ := (A i).support)) fun j _ hj => by
            simp [c, hj]
    rw [hsum]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hd
    simpa [c, hi] using congrFun hd ⟨i, hi⟩
  obtain ⟨c, hc⟩ := solve_finite_support_system h f (op ∘ b)
    (fun i => insert i (A i).support) hsupp hfin
  refine ⟨fun i => unop (c i), fun i => op_injective ?_⟩
  rw [← hf i (fun j => unop (c j))]
  simpa using hc i

private theorem eq_bot_of_jacobson_smul_eq {R : Type*} [Ring R]
    (h : P_176.left R) (W : Ideal R) (hW : W ≤ Ring.jacobson R • W) : W = ⊥ := by
  by_contra hne
  obtain ⟨V, hVW, hVne, hmax⟩ := h W hne
  let K : Submodule R W := Submodule.comap W.subtype V
  have hKmap : K.map W.subtype = V := by
    change (Submodule.comap W.subtype V).map W.subtype = V
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hVW]
  have hK : IsCoatom K := by
    refine ⟨fun he => hVne ?_, fun T hT => ?_⟩
    · rw [← hKmap, he, Submodule.map_subtype_top]
    · have hm := hmax (T.map W.subtype) (hKmap ▸ Submodule.map_mono hT.le)
          (Submodule.map_subtype_le _ _)
      have hm_inj := Submodule.map_injective_of_injective W.injective_subtype
      rcases hm with he | he
      · exact False.elim (hT.ne (hm_inj (he.trans hKmap.symm)).symm)
      · exact hm_inj (he.trans (Submodule.map_subtype_top _).symm)
  have : IsSimpleModule R (W ⧸ K) := isSimpleModule_iff_isCoatom.mpr hK
  have hsmul : Ring.jacobson R • W ≤ V := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun j hj w hw => ?_) fun x y hx hy => V.add_mem hx hy
    have hz := Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator R (W ⧸ K) hj) (K.mkQ ⟨w, hw⟩)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact (show (j • (⟨w, hw⟩ : W) : W) ∈ Submodule.comap W.subtype V from hz)
  exact hVne (le_antisymm hVW (hW.trans hsmul))

private theorem le_principal_of_le_sup_jacobson_smul {R : Type*} [Ring R]
    (hlc : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ) (h : P_176.left R) (L : Ideal R) (a : R)
    (hL : L ≤ Ideal.span {a} ⊔ Ring.jacobson R • L) : L ≤ Ideal.span {a} := by
  classical
  have hex (i : L) : ∃ b : R, ∃ A : L →₀ R,
      (∀ j, A j ∈ Ring.jacobson R) ∧ b * a + A.sum (fun j r => r * j.val) = i.val := by
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp (hL i.property)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have hr : (Submodule.span R (Set.range (fun j : L => j.val))) = L := by
      change Submodule.span R (Set.range (Subtype.val : L → R)) = L
      rw [Subtype.range_coe, Submodule.span_eq]
    rw [← hr, Submodule.mem_ideal_smul_span_iff_exists_sum] at hw
    obtain ⟨A, hA, hAw⟩ := hw
    exact ⟨b, A, hA, hAw ▸ he⟩
  choose b A hA he using hex
  obtain ⟨c, hc⟩ := solve_radical_system hlc A b hA
  let v (i : L) : R := i.val - c i * a
  have hv (i : L) : v i = (A i).sum (fun j r => r * v j) := by
    have hci := sub_eq_iff_eq_add.mp (hc i)
    calc
      v i = b i * a + (A i).sum (fun j r => r * j.val) -
          (b i + (A i).sum (fun j r => r * c j)) * a := by
        dsimp [v]
        rw [hci]
        congr 1
        exact (he i).symm
      _ = (A i).sum (fun j r => r * v j) := by
        simp only [v, add_mul, mul_sub, Finsupp.sum, Finset.sum_sub_distrib,
          Finset.sum_mul, mul_assoc]
        abel
  let W := Ideal.span (Set.range v)
  have hW : W ≤ Ring.jacobson R • W := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [hv]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hA i j)
      (Ideal.subset_span (Set.mem_range_self j))
  have hbot := eq_bot_of_jacobson_smul_eq h W hW
  intro x hx
  have hz : v ⟨x, hx⟩ = 0 := show v ⟨x, hx⟩ ∈ (⊥ : Ideal R) from
    hbot ▸ Ideal.subset_span (Set.mem_range_self _)
  change x - c ⟨x, hx⟩ * a = 0 at hz
  rw [sub_eq_zero.mp hz]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- **T_101290**: right linear compactness and left semi-Noetherianity imply left ACCP. -/
@[dart_ring_theorem]
theorem T_101290 {R : Type*} [Ring R] : P_170.right R ∧ P_176.left R → P_88.left R := by
  rintro ⟨hcompact, hsemi⟩
  classical
  let J : Ideal R := Ring.jacobson R
  have hlc : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ := hcompact
  have hss : IsSemisimpleRing (R ⧸ J) :=
    (TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mp
      (isSemisimpleRing_quotient_jacobson hlc)
  have hRJ : IsSemisimpleModule R (R ⧸ J) := by
    let htor : Module.IsTorsionBySet R (R ⧸ J) (J : Set R) := by
      rintro q ⟨j, hj⟩
      obtain ⟨r, rfl⟩ := J.mkQ_surjective q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right r J hj
    let := htor.module
    exact htor.isSemisimpleModule_iff.mp (inferInstance : IsSemisimpleModule (R ⧸ J) (R ⧸ J))
  have hfinite : IsFiniteLength R (R ⧸ J) := by
    have : Module.Finite R (R ⧸ J) := Module.Finite.of_surjective J.mkQ J.mkQ_surjective
    exact ((IsSemisimpleModule.finite_tfae (R := R) (M := R ⧸ J)).out 1 4).mp this
  have htop : Module.length R (R ⧸ J) ≠ ⊤ := Module.length_ne_top_iff.mpr hfinite
  change WellFoundedGT {I : Ideal R // I.IsPrincipal}
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩
  rintro ⟨f, hf⟩
  let I (n : ℕ) : Ideal R := (f n).val
  have hstrict (n : ℕ) : I n < I (n + 1) := hf n
  have hmono : Monotone I := monotone_nat_of_le_succ fun n => (hstrict n).le
  choose a ha using fun n => (f n).property.principal
  have hgen (n : ℕ) : I n = Ideal.span {a n} := ha n
  let L : Ideal R := ⨆ n, I n
  have hIL (n : ℕ) : I n ≤ L := le_iSup I n
  let K : Ideal R := J • L
  let U (n : ℕ) : Submodule R (R ⧸ K) := Submodule.map K.mkQ (I n)
  have hUm : Monotone U := fun _ _ h => Submodule.map_mono (hmono h)
  have hlength (n : ℕ) : Order.height (U n) ≤ Module.length R (R ⧸ J) := by
    let g : R →ₗ[R] R ⧸ K := K.mkQ.comp (LinearMap.mulRight R (a n))
    have hr : g.range = U n := by
      change g.range = Submodule.map K.mkQ (I n)
      rw [hgen n, show (Ideal.span {a n} : Submodule R R) = Submodule.span R {a n} from rfl,
        Submodule.map_span, Set.image_singleton]
      have hg : g = LinearMap.toSpanSingleton R (R ⧸ K) (K.mkQ (a n)) := by
        apply LinearMap.ext
        intro r
        change K.mkQ (r • a n) = r • K.mkQ (a n)
        exact K.mkQ.map_smul r (a n)
      rw [hg, LinearMap.span_singleton_eq_range]
    have hk : J ≤ LinearMap.ker (g.rangeRestrict) := by
      intro r hrj
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change K.mkQ (r * a n) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hrj (hIL n (by rw [hgen n]; exact Ideal.subset_span (Set.mem_singleton _)))
    let q : R ⧸ J →ₗ[R] g.range := J.liftQ g.rangeRestrict hk
    have hq : Function.Surjective q := by
      intro x
      obtain ⟨r, rfl⟩ := g.surjective_rangeRestrict x
      exact ⟨J.mkQ r, rfl⟩
    rw [← Module.length_submodule, ← hr]
    exact Module.length_le_of_surjective q hq
  let d (n : ℕ) := (Order.height (U n)).toNat
  have hlimit (n : ℕ) : Order.height (U n) ≠ ⊤ := ne_of_lt
    ((hlength n).trans_lt htop.lt_top)
  have hds (i j : ℕ) (hij : U i ≤ U j) (he : d i = d j) : U i = U j := by
    by_contra hne
    have hh := Order.height_strictMono (lt_of_le_of_ne hij hne) (hlimit i).lt_top
    have he' : Order.height (U i) = Order.height (U j) := by
      rw [← ENat.natCast_toNat (hlimit i), ← ENat.natCast_toNat (hlimit j)]
      exact congrArg (fun n : ℕ => (n : ℕ∞)) he
    exact (ne_of_lt hh) he'
  have hb (n : ℕ) : d n ≤ (Module.length R (R ⧸ J)).toNat :=
    ENat.toNat_le_toNat (hlength n) htop
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, d m ≤ d n := by
    let S := {k : ℕ | ∃ i, d i = k}
    have hnonempty : S.Nonempty := ⟨d 0, 0, rfl⟩
    have hbdd : BddAbove S := ⟨_, fun _ ⟨n, hn⟩ => hn ▸ hb n⟩
    obtain ⟨n, hn⟩ := Nat.sSup_mem hnonempty hbdd
    exact ⟨n, fun m => hn ▸ le_csSup hbdd ⟨m, rfl⟩⟩
  have hstage (m : ℕ) : U m ≤ U n := by
    rcases le_total m n with hmn | hnm
    · exact hUm hmn
    · exact (hds n m (hUm hnm)
        (le_antisymm (ENat.toNat_le_toNat (Order.height_mono (hUm hnm)) (hlimit m)) (hn m))).ge
  have hL : L ≤ I n ⊔ K := by
    intro x hx
    have hx' : K.mkQ x ∈ U n := by
      rw [show L = (⨆ m, I m : Submodule R R) from rfl] at hx
      obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hx
      exact hstage m (Submodule.mem_map_of_mem hm)
    rw [sup_comm, ← Submodule.comap_map_mkQ]
    exact hx'
  have haL : L ≤ Ideal.span {a n} := le_principal_of_le_sup_jacobson_smul hlc hsemi L (a n)
    (by simpa only [← hgen n] using hL)
  exact (hstrict n).not_ge ((hIL (n + 1)).trans (by simpa only [← hgen n] using haL))

end DartLean
