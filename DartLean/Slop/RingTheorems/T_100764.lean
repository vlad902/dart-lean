module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingTheorems.T_100764.J2LocalFG
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.RingTheorems.T_100520
import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

universe u

namespace DartLean

/-! # `T_100764` — J-2 ∧ continuous ∧ countable ⟹ Kasch ∧ finitely cogenerated

**Citation.**  None; the proof is this
project's own.  It combines the NN obstruction to J-2 (`NotJ2.not_isJ2_of_chain`) with the
idempotent structure of commutative continuous rings.

**Proof.**  Let `R` be commutative, J-2, continuous (CS + C2) and countable.
1. `R` is orthogonally finite (`T_100520`), so every nonzero idempotent lies above a primitive
   one, the primitive idempotents are finitely many and pairwise orthogonal, and they sum to `1`.
2. Fix a primitive `e`.  `R e` is uniform (CS, `CSOrthFinite.inf_ne_bot_of_le_span`).  If
   `ann(a) ∩ R e = 0` then `R e ≅ R a e`, so by C2 `R a e` is a summand inside `R e`, hence equals
   `R e`, and `a e` is a unit of `R e`.  Hence for every maximal `N ∋ 1 - e` and `a ∈ N`,
   `ann(a) ∩ R e ≠ 0`.  Two such maximal ideals coincide (if `a + b = 1` with `a ∈ N₁`, `b ∈ N₂`,
   uniformity gives `0 ≠ z ∈ R e` killed by `a` and `b`), so `S = R ⧸ (1 - e) ≅ R e` is local.
   **This is the local reduction; no global locality is assumed.**
3. `S` is countable and J-2, so its maximal ideal is finitely generated
   (`NotJ2.fg_maximalIdeal_of_isJ2_of_countable'`, the NN obstruction without the
   zero-dimensionality used before).  Lifting generators, the maximal ideal `N ∋ 1 - e` is
   `(a₁, …, a_r, 1 - e)`; uniformity of `R e` gives `0 ≠ z ∈ ⋂ ann(aᵢ) ∩ R e`, so `N z = 0`.
4. *Kasch.*  Every maximal `M` misses some primitive `e` (they sum to `1`), so `1 - e ∈ M` and
   step 3 gives `z ≠ 0` with `M z = 0`.
5. *Finitely cogenerated.*  With `z_e` from step 3 for each primitive `e`, every nonzero ideal
   contains some `z_e` (it meets some uniform `R e`, and `R z_e` is simple).  So a family of ideals
   with zero intersection has a finite subfamily (one member missing each `z_e`) with zero
   intersection.

Countability is used only to make each maximal ideal countably generated.  The `PROP_000001`
conjunct is implied by `P_134` (which is `commutative_only`) and is kept to match DaRT's shape.
Sides: everything is commutative, so the side-`2` codes are immaterial. -/

namespace ContJ2

variable {R : Type u} [CommRing R]

/-- `e` is a primitive idempotent of the commutative ring `R`, in the form used here. -/
def IsPrim (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ g : R, IsIdempotentElem g → e * g = 0 ∨ e * g = e

theorem IsPrim.isPrimitive {e : R} (he : IsPrim e) : TauCeti.IsPrimitiveIdempotent e :=
  TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq he.1 he.2.1 fun f hf hef _ => by
    rcases he.2.2 f hf with h | h
    · left; rw [← hef, h]
    · right; rw [← hef, h]

theorem IsPrim.mul_eq_zero {e f : R} (he : IsPrim e) (hf : IsPrim f) (hne : e ≠ f) :
    e * f = 0 := by
  rcases he.2.2 f hf.1 with h | h
  · exact h
  rcases hf.2.2 e he.1 with h' | h'
  · rw [mul_comm]; exact h'
  · exact absurd (h.symm.trans ((mul_comm e f).trans h')) hne

/-- A strictly decreasing sequence of idempotents refutes orthogonal finiteness. -/
theorem not_P_39_of_decreasing (a : ℕ → R) (hidem : ∀ n, IsIdempotentElem (a n))
    (hle : ∀ n, a (n + 1) * a n = a (n + 1)) (hne : ∀ n, a (n + 1) ≠ a n) : ¬ P_39 R := by
  have hle' : ∀ i j, i ≤ j → a j * a i = a j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact (hidem i).eq
    | succ j _ ih => rw [← hle j, mul_assoc, ih]
  let d : ℕ → R := fun n => a n - a (n + 1)
  have hd : ∀ i j, i < j → d i * d j = 0 := by
    intro i j hij
    have h1 := hle' i j hij.le
    have h2 := hle' (i + 1) j hij
    have h3 := hle' i (j + 1) (by omega)
    have h4 := hle' (i + 1) (j + 1) (by omega)
    simp only [d]
    rw [mul_comm (a j) (a i)] at h1
    rw [mul_comm (a j) (a (i + 1))] at h2
    rw [mul_comm (a (j + 1)) (a i)] at h3
    rw [mul_comm (a (j + 1)) (a (i + 1))] at h4
    rw [sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]
    ring
  intro horth
  refine horth ⟨d, ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => hne n ?_⟩
  · change (a n - a (n + 1)) * (a n - a (n + 1)) = a n - a (n + 1)
    have h1 := hle n
    have h2 : a n * a (n + 1) = a (n + 1) := by rw [mul_comm]; exact h1
    rw [sub_mul, mul_sub, mul_sub, (hidem n).eq, (hidem (n + 1)).eq, h1, h2]
    ring
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · rw [mul_comm]; exact hd j i h
  · exact (sub_eq_zero.mp hn).symm

/-- In an orthogonally finite commutative ring every nonzero idempotent lies above a primitive
one. -/
theorem exists_isPrim_le (horth : P_39 R) {f : R} (hf : IsIdempotentElem f) (hf0 : f ≠ 0) :
    ∃ e, IsPrim e ∧ e * f = e := by
  by_contra hno
  push Not at hno
  let T := {g : R // IsIdempotentElem g ∧ g ≠ 0 ∧ g * f = g}
  have step : ∀ g : T, ∃ h : T, h.val * g.val = h.val ∧ h.val ≠ g.val := by
    rintro ⟨g, hg, hg0, hgf⟩
    have hnp : ¬ IsPrim g := fun hp => hno g hp hgf
    have : ∃ k, IsIdempotentElem k ∧ g * k ≠ 0 ∧ g * k ≠ g := by
      by_contra hk
      push Not at hk
      refine hnp ⟨hg, hg0, fun k hk' => ?_⟩
      by_cases h0 : g * k = 0
      · exact Or.inl h0
      · exact Or.inr (hk k hk' h0)
    obtain ⟨k, hk, hk0, hkg⟩ := this
    refine ⟨⟨g * k, hg.mul hk, hk0, by rw [mul_right_comm, hgf]⟩, ?_, hkg⟩
    change g * k * g = g * k
    rw [mul_right_comm, hg.eq]
  choose nxt hnxt using step
  let a : ℕ → T := fun n => nxt^[n] ⟨f, hf, hf0, hf.eq⟩
  have ha : ∀ n, a (n + 1) = nxt (a n) := fun n => Function.iterate_succ_apply' nxt n _
  refine not_P_39_of_decreasing (fun n => (a n).val) (fun n => (a n).property.1) (fun n => ?_)
    (fun n => ?_) horth
  · rw [ha]; exact (hnxt _).1
  · rw [ha]; exact (hnxt _).2

theorem finite_isPrim (horth : P_39 R) : {e : R | IsPrim e}.Finite := by
  by_contra hinf
  let φ := Set.Infinite.natEmbedding _ hinf
  refine horth ⟨fun n => (φ n).val, ⟨fun n => (φ n).property.1, fun i j hij => ?_⟩, fun n => (φ n).property.2.1⟩
  exact IsPrim.mul_eq_zero (φ i).property (φ j).property fun h => hij (φ.injective (Subtype.ext h))

/-- The primitive idempotents of an orthogonally finite commutative ring sum to `1`. -/
theorem sum_isPrim (horth : P_39 R) : ∑ e ∈ (finite_isPrim horth).toFinset, e = 1 := by
  classical
  set E := (finite_isPrim horth).toFinset
  set s := ∑ e ∈ E, e
  have hes : ∀ e ∈ E, e * s = e := by
    intro e he
    have he' : IsPrim e := (Set.Finite.mem_toFinset _).mp he
    rw [Finset.mul_sum, Finset.sum_eq_single e]
    · exact he'.1.eq
    · intro f hf hfe
      exact he'.mul_eq_zero ((Set.Finite.mem_toFinset _).mp hf) (Ne.symm hfe)
    · intro h; exact absurd he h
  have hs : IsIdempotentElem s := by
    change s * s = s
    conv_lhs => rw [show s = ∑ e ∈ E, e from rfl, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun e he => hes e he]
  by_contra hne
  have hf0 : 1 - s ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  obtain ⟨e, he, hef⟩ := exists_isPrim_le horth hs.one_sub hf0
  have heE : e ∈ E := (Set.Finite.mem_toFinset _).mpr he
  rw [mul_sub, mul_one, hes e heE, sub_self] at hef
  exact he.2.1 hef.symm

section Continuous

variable (hcs : IsCSRing R) (hC2 : IsC2Ring R)
include hC2

/-- **C2 step.**  If `a` kills no nonzero element of `R e` (`e` primitive) then `a e` is a unit of
`R e`: `R e ≅ R a e`, so C2 makes `R a e` a summand inside `R e`, hence all of it. -/
theorem exists_mul_eq_of_ann {e a : R} (he : IsPrim e)
    (ha : ∀ x ∈ Ideal.span {e}, a * x = 0 → x = 0) : ∃ b, b * (a * e) = e := by
  let f : Ideal.span {e} →ₗ[R] Ideal.span {a * e} :=
    (LinearMap.mulRight R a).restrict (p := Ideal.span {e}) (q := Ideal.span {a * e})
      (fun x hx => by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        exact Ideal.mem_span_singleton'.mpr ⟨r, by simp only [LinearMap.mulRight_apply]; ring⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h : ((x : R) - y) * a = 0 := by
        have := congrArg Subtype.val hxy
        simp only [f, LinearMap.restrict_apply, LinearMap.mulRight_apply] at this
        rw [sub_mul, this, sub_self]
      exact Subtype.ext (sub_eq_zero.mp (ha _ (Submodule.sub_mem _ x.property y.property) (by rw [mul_comm]; exact h)))
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      refine ⟨⟨r * e, Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self e)⟩, Subtype.ext ?_⟩
      simp only [f, LinearMap.restrict_apply, LinearMap.mulRight_apply]
      ring
  obtain ⟨I', hI'⟩ := hC2 (Ideal.span {a * e}) (Ideal.span {e})
    ⟨_, isCompl_span_singleton_idempotent he.1⟩ ⟨(LinearEquiv.ofBijective f hbij).symm⟩
  have hle : (Ideal.span {a * e} : Ideal R) ≤ Ideal.span {e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self e)
  have hne : (Ideal.span {a * e} : Ideal R) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact he.2.1 (ha e (Ideal.mem_span_singleton_self e) h0)
  have heq := CSOrthFinite.span_eq_of_isCompl he.isPrimitive hI' hle hne
  have hmem : e ∈ (Ideal.span {a * e} : Ideal R) := heq ▸ Ideal.mem_span_singleton_self e
  exact Ideal.mem_span_singleton'.mp hmem

/-- Every element of a maximal ideal `N ∋ 1 - e` kills a nonzero element of `R e`. -/
theorem exists_ann_of_mem {e : R} (he : IsPrim e) {N : Ideal R} (hN : N ≠ ⊤) (h1e : 1 - e ∈ N)
    {a : R} (ha : a ∈ N) : ∃ x ∈ Ideal.span {e}, x ≠ 0 ∧ a * x = 0 := by
  by_contra hno
  push Not at hno
  have ha' : ∀ x ∈ Ideal.span {e}, a * x = 0 → x = 0 := fun x hx h0 => by
    by_contra hx0
    exact hno x hx hx0 h0
  obtain ⟨b, hb⟩ := exists_mul_eq_of_ann hC2 he ha'
  have heN : e ∈ N := hb ▸ N.mul_mem_left b (N.mul_mem_right e ha)
  exact hN ((Ideal.eq_top_iff_one N).mpr (by simpa using N.add_mem h1e heN))

include hcs

/-- At most one maximal ideal contains `1 - e`, for `e` primitive. -/
theorem eq_of_isMaximal {e : R} (he : IsPrim e) {N₁ N₂ : Ideal R} (h₁ : N₁.IsMaximal)
    (h₂ : N₂.IsMaximal) (he₁ : 1 - e ∈ N₁) (he₂ : 1 - e ∈ N₂) : N₁ = N₂ := by
  by_contra hne
  have htop := h₁.coprime_of_ne h₂ hne
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ N₁ ⊔ N₂)
  obtain ⟨x, hx, hx0, hax⟩ := exists_ann_of_mem hC2 he h₁.ne_top he₁ ha
  obtain ⟨y, hy, hy0, hby⟩ := exists_ann_of_mem hC2 he h₂.ne_top he₂ hb
  have hint := CSOrthFinite.inf_ne_bot_of_le_span hcs he.isPrimitive
    (A := Ideal.span {x}) (B := Ideal.span {y})
    (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hx)
    (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hy)
    (by rwa [Ne, Ideal.span_singleton_eq_bot]) (by rwa [Ne, Ideal.span_singleton_eq_bot])
  obtain ⟨z, ⟨hzx, hzy⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hint
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hzx
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hzy
  apply hz0
  calc r * x = (a + b) * (r * x) := by rw [hab, one_mul]
    _ = r * (a * x) + s * (b * y) := by linear_combination (-b) * hs
    _ = 0 := by rw [hax, hby, mul_zero, mul_zero, add_zero]

/-- **The local step.**  For `e` primitive and a maximal ideal `N ∋ 1 - e`, some nonzero
`z ∈ R e` is killed by `N`.  `R ⧸ (1 - e)` is local, countable and J-2, so its maximal ideal is
finitely generated; lift the generators and intersect their annihilators inside the uniform
ideal `R e`. -/
theorem exists_kasch_witness (hJ : IsJ2 R) [Countable R] {e : R} (he : IsPrim e) {N : Ideal R}
    (hN : N.IsMaximal) (h1e : 1 - e ∈ N) :
    ∃ z ∈ Ideal.span {e}, z ≠ 0 ∧ ∀ m ∈ N, m * z = 0 := by
  classical
  set K : Ideal R := Ideal.span {1 - e} with hK
  let π := Ideal.Quotient.mk K
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hKN : K ≤ N := by rw [hK, Ideal.span_le, Set.singleton_subset_iff]; exact h1e
  have hKtop : K ≠ ⊤ := fun h => hN.ne_top (top_le_iff.mp (h ▸ hKN))
  have : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hKtop
  have hπ1e : π (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  -- every maximal ideal of `R ⧸ K` pulls back to `N`
  have hcomap : ∀ P : Ideal (R ⧸ K), P.IsMaximal → P.comap π = N := fun P hP => by
    have := Ideal.comap_isMaximal_of_surjective π hπ (K := P)
    refine eq_of_isMaximal hcs hC2 he this hN ?_ h1e
    rw [Ideal.mem_comap, hπ1e]; exact P.zero_mem
  have : IsLocalRing (R ⧸ K) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (R ⧸ K)
    refine IsLocalRing.of_unique_max_ideal ⟨P, hP, fun Q hQ => ?_⟩
    rw [← Ideal.map_comap_of_surjective π hπ Q, ← Ideal.map_comap_of_surjective π hπ P,
      hcomap Q hQ, hcomap P hP]
  have : Countable (R ⧸ K) := hπ.countable
  have hJS : IsJ2 (R ⧸ K) := IsJ2.of_finiteType hJ inferInstance
  obtain ⟨T, hT⟩ := NotJ2.fg_maximalIdeal_of_isJ2_of_countable' hJS
  have hcm := hcomap _ (IsLocalRing.maximalIdeal.isMaximal (R ⧸ K))
  have hlift : ∀ t ∈ T, ∃ a ∈ N, π a = t := by
    intro t ht
    obtain ⟨a, rfl⟩ := hπ t
    refine ⟨a, ?_, rfl⟩
    rw [← hcm, Ideal.mem_comap, ← hT]
    exact Ideal.subset_span ht
  choose! g hgN hgπ using hlift
  have hann : ∀ t ∈ T, ∃ x ∈ Ideal.span {e}, x ≠ 0 ∧ g t * x = 0 := fun t ht =>
    exists_ann_of_mem hC2 he hN.ne_top h1e (hgN t ht)
  choose! x hxe hx0 hgx using hann
  -- a common nonzero element of the annihilators, by uniformity of `R e`
  have hcommon : ∀ T' : Finset (R ⧸ K), T' ⊆ T →
      ∃ z ∈ Ideal.span {e}, z ≠ 0 ∧ ∀ t ∈ T', g t * z = 0 := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨e, Ideal.mem_span_singleton_self e, he.2.1, by simp⟩
    | insert t T' _ ih =>
      intro hsub
      obtain ⟨z, hze, hz0, hz⟩ := ih (fun u hu => hsub (Finset.mem_insert_of_mem hu))
      have htT : t ∈ T := hsub (Finset.mem_insert_self t T')
      have hint := CSOrthFinite.inf_ne_bot_of_le_span hcs he.isPrimitive
        (A := Ideal.span {z}) (B := Ideal.span {x t})
        (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hze)
        (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hxe t htT)
        (by rwa [Ne, Ideal.span_singleton_eq_bot]) (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0 t htT)
      obtain ⟨w, ⟨hwz, hwx⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hint
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hwz
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hwx
      refine ⟨r * z, Ideal.mul_mem_left _ r hze, hw0, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rw [← hs, mul_left_comm, hgx u htT, mul_zero]
      · rw [mul_left_comm, hz u hu, mul_zero]
  obtain ⟨z, hze, hz0, hz⟩ := hcommon T subset_rfl
  refine ⟨z, hze, hz0, fun m hm => ?_⟩
  have hker : Ideal.span (g '' (T : Set (R ⧸ K))) ⊔ K ≤ LinearMap.ker (LinearMap.mulRight R z) := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact hz t ht
    · rw [hK, Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hze
      change (1 - e) * (r * e) = 0
      rw [mul_left_comm, sub_mul, one_mul, he.1.eq, sub_self, mul_zero]
  have hmS' : m ∈ Ideal.span (g '' (T : Set (R ⧸ K))) ⊔ K := by
    have hmap : Ideal.map π (Ideal.span (g '' (T : Set (R ⧸ K)))) =
        IsLocalRing.maximalIdeal _ := by
      rw [Ideal.map_span, Set.image_image, Set.image_congr (fun t ht => hgπ t ht), Set.image_id',
        hT]
    have : m ∈ (Ideal.map π (Ideal.span (g '' (T : Set (R ⧸ K))))).comap π := by
      rw [hmap, hcm]; exact hm
    rwa [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
  exact hker hmS'

end Continuous

/-- **The core of T_100764** for commutative rings. -/
theorem P_81_and_P_103 (hcs : IsCSRing R) (hC2 : IsC2Ring R) (horth : P_39 R) (hJ : IsJ2 R)
    [Countable R] : P_81.left R ∧ P_103.left R := by
  classical
  set E := (finite_isPrim horth).toFinset
  have hsum := sum_isPrim horth
  have hmemE : ∀ e, e ∈ E ↔ IsPrim e := fun e => Set.Finite.mem_toFinset _
  have hmax : ∀ e, IsPrim e → ∃ N : Ideal R, N.IsMaximal ∧ 1 - e ∈ N := by
    intro e he
    have hne : (Ideal.span {1 - e} : Ideal R) ≠ ⊤ := by
      intro htop
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp htop)
      apply he.2.1
      calc e = r * (1 - e) * e := by rw [hr, one_mul]
        _ = 0 := by rw [mul_assoc, sub_mul, one_mul, he.1.eq, sub_self, mul_zero]
    obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal _ hne
    exact ⟨N, hN, hle (Ideal.mem_span_singleton_self _)⟩
  refine ⟨p81_left_of_forall_isMaximal_ann fun m hm => ?_, ?_⟩
  · obtain ⟨e, heE, hem⟩ : ∃ e ∈ E, e ∉ m := by
      by_contra hall
      push Not at hall
      exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (hsum ▸ Ideal.sum_mem m hall))
    have he := (hmemE e).mp heE
    have h1e : 1 - e ∈ m := by
      have h0 : e * (1 - e) ∈ m := by
        rw [mul_sub, mul_one, he.1.eq, sub_self]; exact m.zero_mem
      exact (hm.isPrime.mem_or_mem h0).resolve_left hem
    obtain ⟨z, -, hz0, hz⟩ := exists_kasch_witness hcs hC2 hJ he hm h1e
    exact ⟨z, hz0, hz⟩
  · -- the finitely many "socle generators" `z e`
    have hwit : ∀ e, IsPrim e → ∃ N : Ideal R, N.IsMaximal ∧
        ∃ z ∈ Ideal.span {e}, z ≠ 0 ∧ ∀ m ∈ N, m * z = 0 := by
      intro e he
      obtain ⟨N, hN, h1e⟩ := hmax e he
      exact ⟨N, hN, exists_kasch_witness hcs hC2 hJ he hN h1e⟩
    choose! N hN z hze hz0 hz using hwit
    have key : ∀ A : Ideal R, A ≠ ⊥ → ∃ e ∈ E, z e ∈ A := by
      intro A hA
      obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
      have hsa : ∑ e ∈ E, a * e ≠ 0 := by rwa [← Finset.mul_sum, hsum, mul_one]
      obtain ⟨e, heE, hae⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsa
      have he := (hmemE e).mp heE
      have hint := CSOrthFinite.inf_ne_bot_of_le_span hcs he.isPrimitive
        (A := Ideal.span {a * e}) (B := Ideal.span {z e})
        (by rw [Ideal.span_le, Set.singleton_subset_iff]
            exact Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self e))
        (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hze e he)
        (by rwa [Ne, Ideal.span_singleton_eq_bot]) (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hz0 e he)
      obtain ⟨w, ⟨hwa, hwz⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hint
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hwa
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hwz
      have hsN : s ∉ N e := fun hsN => hw0 (by rw [← hs]; exact hz e he s hsN)
      obtain ⟨y, i, hi, hyi⟩ := (hN e he).exists_inv hsN
      refine ⟨e, heE, ?_⟩
      have : z e = y * (r * (a * e)) := by
        calc z e = (y * s + i) * z e := by rw [hyi, one_mul]
          _ = y * (s * z e) + i * z e := by ring
          _ = y * (r * (a * e)) := by rw [hs, hz e he i hi, add_zero]
      rw [this]
      exact A.mul_mem_left y (A.mul_mem_left r (A.mul_mem_right e haA))
    intro ι F hF
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨∅, by simpa using hF⟩
    have hidx : ∀ e ∈ E, ∃ i, z e ∉ F i := by
      intro e heE
      by_contra hall
      push Not at hall
      have : z e ∈ ⨅ i, F i := Submodule.mem_iInf _ |>.mpr hall
      rw [hF] at this
      exact hz0 e ((hmemE e).mp heE) this
    choose! idx hidx using hidx
    refine ⟨E.image idx, ?_⟩
    by_contra hne
    obtain ⟨e, heE, hzA⟩ := key _ hne
    exact hidx e heE ((iInf₂_le (f := fun i (_ : i ∈ E.image idx) => F i) (idx e)
      (Finset.mem_image_of_mem idx heE) :
        (⨅ i ∈ E.image idx, F i) ≤ F (idx e)) hzA)

end ContJ2

/-- **T_100764** (side codes `0 ∧ 2 ∧ 0 ⟹ 2 ∧ 2`): "ring is J-2 AND ring is continuous on the left
AND ring is countable ===> ring is Kasch on the left AND ring is finitely cogenerated on the left". -/
@[dart_ring_theorem]
theorem T_100764 {R : Type u} [Ring R] :
    P_134 R ∧ P_92.left R ∧ P_149 R → P_81.left R ∧ P_103.left R := by
  rintro ⟨⟨hc, hJ⟩, h92, h149⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have horth : P_39 R := T_100520 ⟨hc, hJ⟩
  have : Countable R := h149
  exact ContJ2.P_81_and_P_103 h92.1 h92.2 horth hJ

end DartLean
