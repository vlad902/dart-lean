module

public import DartLean.Slop.RingTheorems.T_101343.OrderBlock

@[expose] public section

universe u w

namespace DartLean

/-! # The FPF step: blocks of `Q` inside `R` are closed under the Nakayama map (for `T_101343`)

Let `ι : R → Q` be a two-sided order (`IsOrder`) in a semiprimary, right Artinian ring `Q` with
`R` left FPF.  Let `e₁, …, eₙ` be a complete family of orthogonal idempotents of `Q` with simple
tops, `Sᵢ` a simple left ideal essential in `Q eᵢ`, and `f` an idempotent with simple top
`Q / topKernel Q f ≅ Sᵢ`.  Write `𝒜 a :⟺ Q a Q ⊆ ι(R)`.

**`forall_mul_mem_range_of_fpf` (E).**  `𝒜 eᵢ ⟹ 𝒜 f`.  If some `0 ≠ x₀ ∈ Sᵢ` generates a simple
`R`-module `R x₀`, this is the order lemma `forall_mul_mem_range_of_simple`.  Otherwise there are
`x, y ∈ Sᵢ` with `x ≠ 0` and `y ∉ R x`, and `false_of_fpf` derives a contradiction:
1. (`exists_block_idem`) the block idempotent `ε = ∑ {eⱼ | ēⱼ h̄ = ēⱼ}` of `e = eᵢ` (`h̄` the
   central idempotent with `Q̄ ē Q̄ = Q̄ h̄`) has `e ε = ε e = e`, `ε ∈ Q e Q` and `ε̄` central;
   so `Q ε Q ⊆ ι(R)`, and `ε = e + ∑ τₖ σₖ` with `σₖ ∈ e Q (ε - e)`.
2. `K' = R x + ∑ R x σₖ` is a left ideal of `R`.  `R / K'` is not a generator: a map
   `R / K' → R` is `· a` with `K' a = 0`, so `e a, σₖ a ∈ J`
   (`mem_jacobson_of_mul_eq_zero`) and `ε a ∈ J`; the left ideal
   `{a | ε a ∈ J}` misses `1`.  Since `R` is left FPF, `R / K'` is not faithful.
3. The core `I₀ = {z | z R ⊆ K'}` is a nonzero two-sided ideal with `I₀ Q ⊆ I₀` (as `z = z ε`
   and `ε Q ⊆ R`), hence `Q I₀ = I₀` (injective endomorphisms `y ↦ s y` of the right Artinian
   module `I₀ Q` are onto).  A nonzero `w = z p e ∈ I₀` has `Q w ⊆ R x`, while `Q w ⊇ Sᵢ ∋ y`.

**`forall_mul_mem_range_of_nu` (F).**  If `ν` is injective on isomorphism classes of tops and
`𝒜 eᵢ ⟹ 𝒜 e_{ν i}` for all `i`, then also `𝒜 e_{ν i} ⟹ 𝒜 eᵢ` (counting,
`exists_rel_of_finite`, and saturation under isomorphic tops,
`forall_mul_mem_range_of_nonempty_linearEquiv`).
-/

namespace QF101343

open MulOpposite TwoSidedSpan SemiprimaryTop TwoSidedOrder

section Block

variable {Q : Type w} [Ring Q] [IsSemiprimaryRing Q]

local notation "π" => Ideal.Quotient.mk (Ring.jacobson Q)

/-- **The block idempotent of `e i`.**  For a complete family of orthogonal idempotents with
simple tops, there is an idempotent `ε ∈ Q (e i) Q` with `e i ε = ε e i = e i` and `ε̄` central
in `Q ⧸ J`. -/
theorem exists_block_idem {n : ℕ} {e : Fin n → Q} (he : CompleteOrthogonalIdempotents e)
    (hmax : ∀ j, (topKernel Q (e j)).IsMaximal) (i : Fin n) :
    ∃ ε : Q, IsIdempotentElem ε ∧ e i * ε = e i ∧ ε * e i = e i ∧
      ε ∈ TwoSidedIdeal.span {e i} ∧ ∀ x, π ε * x = x * π ε := by
  classical
  obtain ⟨h, hh, hc, hmem, m, p, q, hpq⟩ := exists_central_idem_of_elem (π (e i))
  set T := Finset.univ.filter (fun j => π (e j) * h = π (e j)) with hT
  have hiT : i ∈ T := by
    rw [hT, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hmem _).mp (TwoSidedIdeal.subset_span rfl)⟩
  have hπε : π (∑ j ∈ T, e j) = h := by
    have hterm : ∀ j, π (e j) * h = if j ∈ T then π (e j) else 0 := fun j => by
      split_ifs with hj
      · exact (Finset.mem_filter.mp hj).2
      · rcases mk_mul_eq_zero_or_eq (hmax j) hc hh with h0 | h1
        · exact h0
        · exact absurd (show j ∈ T from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) hj
    calc π (∑ j ∈ T, e j) = ∑ j, if j ∈ T then π (e j) else 0 := by
          rw [map_sum, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ j, π (e j) * h := Finset.sum_congr rfl fun j _ => (hterm j).symm
      _ = h := by rw [← Finset.sum_mul, ← map_sum, he.complete, map_one, one_mul]
  refine ⟨∑ j ∈ T, e j, he.isIdempotentElem_sum, he.mul_sum_of_mem hiT, ?_, ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact (he.idem i).eq
    · intro j _ hji; exact he.ortho hji
    · intro hi; exact absurd hiT hi
  · refine sum_mem fun j hj => ?_
    choose p' hp' using fun k => Ideal.Quotient.mk_surjective (p k)
    choose q' hq' using fun k => Ideal.Quotient.mk_surjective (q k)
    refine mem_of_isIdempotentElem_of_sub_mem_jacobson (he.idem j)
      (i := e j * ∑ k, p' k * e i * q' k)
      (TwoSidedIdeal.mul_mem_left _ _ _ (sum_mem_span (e i) p' q')) ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_sum]
    simp only [map_mul, hp', hq']
    rw [← hpq, (Finset.mem_filter.mp hj).2, sub_self]
  · rw [hπε]; exact hc

end Block

section FPF

variable {R : Type u} {Q : Type w} [Ring R] [Ring Q] [IsSemiprimaryRing Q] {ι : R →+* Q}

local notation "π" => Ideal.Quotient.mk (Ring.jacobson Q)

/-- **The FPF contradiction.**  With `Q (e i) Q ⊆ ι(R)` and `S` a simple left ideal essential
in `Q (e i)`, there are no `x, y ∈ S` with `x ≠ 0` and `y ∉ ι(R) x`. -/
theorem false_of_fpf (hι : IsOrder ι) (h79 : P_79.{u}.left R) [IsArtinianRing Qᵐᵒᵖ] {n : ℕ}
    {e : Fin n → Q} (he : CompleteOrthogonalIdempotents e)
    (hmax : ∀ j, (topKernel Q (e j)).IsMaximal) {i : Fin n} {S : Ideal Q}
    (hS : IsSimpleModule Q S) (hess : IsEssentialIn S (Ideal.span {e i}))
    (hA : ∀ p q, p * e i * q ∈ Set.range ι) {x y : Q} (hxS : x ∈ S) (hx0 : x ≠ 0)
    (hyS : y ∈ S) (hy : ∀ r : R, ι r * x ≠ y) : False := by
  classical
  set e₀ := e i with he₀def
  have he₀ : IsIdempotentElem e₀ := he.idem i
  have hxe : x * e₀ = x := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hess.le hxS)
    rw [← hq, mul_assoc, he₀.eq]
  -- Step 1: the block idempotent
  obtain ⟨ε, hε, heε, hεe, hεspan, hεc⟩ := exists_block_idem he hmax i
  rw [← he₀def] at heε hεe hεspan
  have hAε : ∀ p q, p * ε * q ∈ Set.range ι := forall_mul_mem_range_of_mem_span hA hεspan
  set d := ε - e₀ with hd
  have hdd : d * d = d := by
    rw [hd, sub_mul, mul_sub, mul_sub, hε.eq, heε, hεe, he₀.eq]; abel
  have hde : d * e₀ = 0 := by rw [hd, sub_mul, hεe, he₀.eq, sub_self]
  have hdε : d * ε = d := by rw [hd, sub_mul, hε.eq, heε]
  obtain ⟨m, p, q, hpq⟩ :=
    exists_sum_of_mem_span (sub_mem hεspan (TwoSidedIdeal.subset_span rfl) :
      d ∈ TwoSidedIdeal.span {e₀})
  set σ : Fin m → Q := fun k => e₀ * q k * d with hσ
  set τ : Fin m → Q := fun k => d * p k * e₀ with hτ
  have hεsum : ε = e₀ + ∑ k, τ k * σ k := by
    have h1 : d * d * d = d * (∑ k, p k * e₀ * q k) * d := by rw [← hpq]
    have h2 : d = ∑ k, τ k * σ k := by
      have h0 : d = d * d * d := by rw [hdd, hdd]
      rw [h0, h1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hσ, hτ]
      calc d * (p k * e₀ * q k) * d = d * p k * (e₀ * e₀) * q k * d := by
            rw [he₀.eq]; simp only [mul_assoc]
        _ = d * p k * e₀ * (e₀ * q k * d) := by simp only [mul_assoc]
    rw [← h2, hd, add_sub_cancel]
  have heσ : ∀ k, e₀ * σ k = σ k := fun k => by
    simp only [hσ, ← mul_assoc, he₀.eq]
  have hσe : ∀ k, σ k * e₀ = 0 := fun k => by simp only [hσ, mul_assoc, hde, mul_zero]
  have hσε : ∀ k, σ k * ε = σ k := fun k => by simp only [hσ, mul_assoc, hdε]
  -- the elements `x`, `x σₖ` of `ι(R)`
  have hxR : x ∈ Set.range ι := by
    obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton'.mp (hess.le hxS)
    simpa [← hq₀] using hA q₀ 1
  obtain ⟨x', hx'⟩ := hxR
  have hsR : ∀ k, x * σ k ∈ Set.range ι := fun k => by
    have : x * σ k = x * e₀ * (q k * d) := by simp only [hσ, mul_assoc]
    rw [this]
    exact hA x (q k * d)
  choose s hs using hsR
  -- Step 2: the left ideal `K' = R x + ∑ R x σₖ`
  let K' : Ideal R :=
    { carrier := {b | ∃ (r : R) (c : Fin m → R), ι b = ι r * x + ∑ k, ι (c k) * (x * σ k)}
      add_mem' := by
        rintro b b' ⟨r, c, hb⟩ ⟨r', c', hb'⟩
        refine ⟨r + r', c + c', ?_⟩
        simp only [map_add, hb, hb', Pi.add_apply, add_mul, Finset.sum_add_distrib]
        abel
      zero_mem' := ⟨0, 0, by simp⟩
      smul_mem' := by
        rintro a b ⟨r, c, hb⟩
        refine ⟨a * r, fun k => a * c k, ?_⟩
        simp only [smul_eq_mul, map_mul, hb, mul_add, Finset.mul_sum, mul_assoc] }
  have hmemK : ∀ b, b ∈ K' ↔ ∃ (r : R) (c : Fin m → R),
      ι b = ι r * x + ∑ k, ι (c k) * (x * σ k) := fun _ => Iff.rfl
  have hx'K : x' ∈ K' := (hmemK _).mpr ⟨1, 0, by simp [hx']⟩
  have hsK : ∀ k, s k ∈ K' := fun k => (hmemK _).mpr
    ⟨0, Pi.single k 1, by simp [hs, Pi.single_apply]⟩
  have hKε : ∀ b ∈ K', ι b * ε = ι b := by
    intro b hb
    obtain ⟨r, c, hb⟩ := (hmemK b).mp hb
    have hxε : x * ε = x := by rw [← hxe, mul_assoc, heε]
    rw [hb, add_mul, Finset.sum_mul]
    simp only [mul_assoc, hσε, hxε]
  have hKe : ∀ b ∈ K', ∃ r : R, ι b * e₀ = ι r * x := by
    intro b hb
    obtain ⟨r, c, hb⟩ := (hmemK b).mp hb
    refine ⟨r, ?_⟩
    rw [hb, add_mul, Finset.sum_mul]
    simp only [mul_assoc, hσe, mul_zero, Finset.sum_const_zero, add_zero, hxe]
  -- `R / K'` is not a generator, hence not faithful
  have hnf : ¬ FaithfulSMul R (R ⧸ K') := by
    intro hfaith
    obtain ⟨N, F, hF⟩ := h79 (R ⧸ K') inferInstance hfaith
    let L : Ideal R :=
      { carrier := {b | ε * ι b ∈ Ring.jacobson Q}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add, mul_add] at ha hb ⊢
          exact add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c b hb => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hb ⊢
          rw [← Ideal.Quotient.eq_zero_iff_mem] at hb ⊢
          rw [map_mul, map_mul, ← mul_assoc, hεc, mul_assoc, ← map_mul, hb, mul_zero] }
    have hmemL : ∀ b, b ∈ L ↔ ε * ι b ∈ Ring.jacobson Q := fun _ => Iff.rfl
    have hann : ∀ j, ∀ b ∈ K', b * F (Pi.single j (Submodule.Quotient.mk 1 : R ⧸ K')) = 0 := by
      intro j b hb
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', ← Submodule.Quotient.mk_smul,
        smul_eq_mul, mul_one, (Submodule.Quotient.mk_eq_zero K').mpr hb, Pi.single_zero,
        map_zero]
    have haL : ∀ j, F (Pi.single j (Submodule.Quotient.mk 1 : R ⧸ K')) ∈ L := by
      intro j
      set a := F (Pi.single j (Submodule.Quotient.mk 1 : R ⧸ K'))
      have hxa : x * ι a = 0 := by rw [← hx', ← map_mul, hann j _ hx'K, map_zero]
      have h1 : e₀ * ι a ∈ Ring.jacobson Q :=
        mem_jacobson_of_mul_eq_zero he₀ (hmax i) hxe hx0 (by rw [← mul_assoc, he₀.eq])
          (by rw [← mul_assoc, hxe, hxa])
      have h2 : ∀ k, σ k * ι a ∈ Ring.jacobson Q := fun k =>
        mem_jacobson_of_mul_eq_zero he₀ (hmax i) hxe hx0 (by rw [← mul_assoc, heσ])
          (by rw [← mul_assoc, ← hs, ← map_mul, hann j _ (hsK k), map_zero])
      rw [hmemL, hεsum, add_mul, Finset.sum_mul]
      exact add_mem h1 (sum_mem fun k _ => by
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (h2 k))
    have hFL : ∀ w, F w ∈ L := by
      intro w
      rw [← Finset.univ_sum_single w, map_sum]
      refine sum_mem fun j _ => ?_
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective K' (w j)
      have : Pi.single j (w j) =
          y • (Pi.single j (Submodule.Quotient.mk 1 : R ⧸ K') : Fin N → R ⧸ K') := by
        rw [← hy, ← Pi.single_smul', ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [this, map_smul]
      exact L.smul_mem y (haL j)
    obtain ⟨w, hw⟩ := hF 1
    have hεJ : ε ∈ Ring.jacobson Q := by
      have := hFL w
      rwa [hw, hmemL, map_one, mul_one] at this
    exact not_mem_jacobson_of_isMaximal_topKernel (hmax i)
      (by rw [← he₀def, ← heε]; exact Ideal.mul_mem_left _ _ hεJ)
  -- Step 3: the core `I₀`
  obtain ⟨z, hzK, hz0⟩ : ∃ z : R, (∀ y, z * y ∈ K') ∧ z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hnf ⟨fun {r₁ r₂} h => sub_eq_zero.mp (hcon _ fun y => ?_)⟩
    have := h (Submodule.Quotient.mk y)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      smul_eq_mul, smul_eq_mul, ← sub_mul] at this
    exact this
  let T : Set Q := {t | ∃ z : R, ι z = t ∧ ∀ y, z * y ∈ K'}
  have hTε : ∀ t ∈ T, t * ε = t := by
    rintro _ ⟨z, rfl, hz⟩
    exact hKε z (by simpa using hz 1)
  have hTr : ∀ t ∈ T, ∀ q, t * q ∈ T := by
    rintro t ht q
    obtain ⟨c, hc⟩ := hAε 1 q
    obtain ⟨z, rfl, hz⟩ := ht
    refine ⟨z * c, ?_, fun y => by rw [mul_assoc]; exact hz _⟩
    rw [map_mul, hc, one_mul, ← mul_assoc, hTε _ ⟨z, rfl, hz⟩]
  have hTl : ∀ t ∈ T, ∀ r : R, ι r * t ∈ T := by
    rintro _ ⟨z, rfl, hz⟩ r
    exact ⟨r * z, map_mul _ _ _, fun y => by rw [mul_assoc]; exact K'.smul_mem r (hz y)⟩
  let Tm : Submodule Qᵐᵒᵖ Qᵐᵒᵖ :=
    { carrier := {y | unop y ∈ T}
      add_mem' := by
        rintro _ _ ⟨z, hz, hzK⟩ ⟨z', hz', hz'K⟩
        refine ⟨z + z', by rw [map_add, hz, hz', unop_add], fun y => ?_⟩
        rw [add_mul]; exact K'.add_mem (hzK y) (hz'K y)
      zero_mem' := ⟨0, by simp, fun y => by simp⟩
      smul_mem' := fun c y hy => by
        change unop (c * y) ∈ T
        rw [unop_mul]; exact hTr _ hy _ }
  have hTq : ∀ t ∈ T, ∀ q, q * t ∈ T := by
    intro t ht q
    obtain ⟨a, s', hs', hsq⟩ := hι.left q
    let φ : Tm →ₗ[Qᵐᵒᵖ] Tm := (LinearMap.toSpanSingleton Qᵐᵒᵖ Qᵐᵒᵖ (op (ι s'))).restrict
      (fun y hy => by
        change unop (y • op (ι s')) ∈ T
        rw [smul_eq_mul, unop_mul, unop_op]; exact hTl _ hy _)
    have hφ : ∀ y : Tm, unop (φ y : Qᵐᵒᵖ) = ι s' * unop (y : Qᵐᵒᵖ) := fun y => by
      change unop ((y : Qᵐᵒᵖ) • op (ι s')) = _
      rw [smul_eq_mul, unop_mul, unop_op]
    have hinj : Function.Injective φ := fun y y' h => by
      apply Subtype.ext
      apply unop_injective
      have := congrArg (fun w : Tm => unop (w : Qᵐᵒᵖ)) h
      simp only [hφ] at this
      exact hs'.mul_left_cancel this
    obtain ⟨y, hy⟩ := IsArtinian.surjective_of_injective_endomorphism φ hinj
      ⟨op (ι a * t), hTl t ht a⟩
    have hy' := congrArg (fun w : Tm => unop (w : Qᵐᵒᵖ)) hy
    simp only [hφ, unop_op] at hy'
    have : unop (y : Qᵐᵒᵖ) = q * t := hs'.mul_left_cancel (by rw [hy', ← mul_assoc, hsq])
    rw [← this]
    exact y.property
  -- Step 4: a nonzero `w ∈ T` with `w e = w`, and `Q w ⊆ R x`
  obtain ⟨m', p', q', hpq'⟩ := exists_sum_of_mem_span hεspan
  have hzT : ι z ∈ T := ⟨z, rfl, hzK⟩
  obtain ⟨k, hk⟩ : ∃ k, ι z * p' k * e₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hz0
    apply hι.inj
    rw [map_zero, ← hTε _ hzT, hpq', Finset.mul_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [← mul_assoc, ← mul_assoc, hcon k, zero_mul]
  set w := ι z * p' k * e₀ with hw
  have hwT : w ∈ T := by rw [hw, mul_assoc]; exact hTr _ hzT _
  have hwe : w * e₀ = w := by rw [hw, mul_assoc, he₀.eq]
  have hQw : ∀ q, ∃ r : R, q * w = ι r * x := by
    intro q
    obtain ⟨b, hb, hbK⟩ := hTq w hwT q
    obtain ⟨r, hr⟩ := hKe b (by simpa using hbK 1)
    exact ⟨r, by rw [← hr, hb, mul_assoc, hwe]⟩
  -- Step 5: `S ⊆ Q w`
  have hle : Ideal.span {w} ≤ Ideal.span {e₀} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hw]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hne := hess.2 _ hle (by
    intro h; exact hk (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨s₀, ⟨hs₀S, hs₀w⟩, hs₀⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton'.mp hs₀w
  obtain ⟨q₂, hq₂⟩ := IsSimpleModule.toSpanSingleton_surjective Q
    (show (⟨s₀, hs₀S⟩ : S) ≠ 0 from fun h => hs₀ (congrArg Subtype.val h)) ⟨y, hyS⟩
  rw [LinearMap.toSpanSingleton_apply] at hq₂
  have hy2 : y = q₂ * q₁ * w := by
    rw [mul_assoc, hq₁]
    exact (congrArg Subtype.val hq₂).symm
  obtain ⟨r, hr⟩ := hQw (q₂ * q₁)
  exact hy r (by rw [← hr, hy2])

/-- **E (the FPF step).**  With `R` left FPF, `Q (e i) Q ⊆ ι(R)` and `S` the simple essential
socle of `Q (e i)` isomorphic to the top of `f`, also `Q f Q ⊆ ι(R)`. -/
theorem forall_mul_mem_range_of_fpf (hι : IsOrder ι) (h79 : P_79.{u}.left R)
    [IsArtinianRing Qᵐᵒᵖ] {n : ℕ} {e : Fin n → Q} (he : CompleteOrthogonalIdempotents e)
    (hmax : ∀ j, (topKernel Q (e j)).IsMaximal) {i : Fin n} {S : Ideal Q}
    (hS : IsSimpleModule Q S) (hess : IsEssentialIn S (Ideal.span {e i})) {f : Q}
    (hf : IsIdempotentElem f) (hfmax : (topKernel Q f).IsMaximal)
    (hσ : Nonempty ((Q ⧸ topKernel Q f) ≃ₗ[Q] S))
    (hA : ∀ p q, p * e i * q ∈ Set.range ι) : ∀ p q, p * f * q ∈ Set.range ι := by
  by_cases hcase : ∃ x₀ ∈ S, x₀ ≠ 0 ∧ ∀ r : R, ι r * x₀ ≠ 0 → ∃ r' : R, ι r' * (ι r * x₀) = x₀
  · obtain ⟨x₀, hx₀S, hx₀, hX⟩ := hcase
    exact forall_mul_mem_range_of_simple hι (isSimpleModule_span_of_mem hS hx₀S hx₀) hX hf hfmax
      (exists_mul_mul_ne_zero_of_nonempty_linearEquiv hf hfmax hS hσ hx₀S hx₀)
  exfalso
  push Not at hcase
  have := IsSimpleModule.nontrivial Q S
  obtain ⟨⟨x₁, hx₁S⟩, hx₁0⟩ := exists_ne (0 : S)
  obtain ⟨r₀, hr₀, hno⟩ := hcase x₁ hx₁S (fun h => hx₁0 (Subtype.ext h))
  exact false_of_fpf hι h79 he hmax hS hess hA (S.mul_mem_left _ hx₁S) hr₀ hx₁S hno

end FPF

/-! ### F: counting -/

section Counting

variable {R : Type u} {Q : Type w} [Ring R] [Ring Q] [IsSemiprimaryRing Q] {ι : R →+* Q}

/-- **F (counting).**  If `ν` is injective on isomorphism classes of tops and `𝒜 eⱼ ⟹ 𝒜 e_{ν j}`
for all `j`, then `𝒜 e_{ν i} ⟹ 𝒜 eᵢ`. -/
theorem forall_mul_mem_range_of_nu {n : ℕ} {e : Fin n → Q} (he : ∀ j, IsIdempotentElem (e j))
    {ν : Fin n → Fin n}
    (hrel : ∀ i j, Nonempty ((Q ⧸ topKernel Q (e (ν i))) ≃ₗ[Q] (Q ⧸ topKernel Q (e (ν j)))) →
      Nonempty ((Q ⧸ topKernel Q (e i)) ≃ₗ[Q] (Q ⧸ topKernel Q (e j))))
    (hE : ∀ j, (∀ p q, p * e j * q ∈ Set.range ι) → ∀ p q, p * e (ν j) * q ∈ Set.range ι)
    (i : Fin n) (hi : ∀ p q, p * e (ν i) * q ∈ Set.range ι) :
    ∀ p q, p * e i * q ∈ Set.range ι := by
  let 𝒜 := {j : Fin n // ∀ p q, p * e j * q ∈ Set.range ι}
  let r : 𝒜 → 𝒜 → Prop := fun a b =>
    Nonempty ((Q ⧸ topKernel Q (e a.val)) ≃ₗ[Q] (Q ⧸ topKernel Q (e b.val)))
  have hr : Equivalence r :=
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩
  obtain ⟨⟨j, hj⟩, hji⟩ := exists_rel_of_finite hr (fun a => ⟨ν a.val, hE a.val a.property⟩)
    (fun a b h => hrel a.val b.val h) ⟨ν i, hi⟩
  exact forall_mul_mem_range_of_nonempty_linearEquiv (he j) (he i) (hrel j i hji) hj

end Counting

end QF101343

end DartLean
