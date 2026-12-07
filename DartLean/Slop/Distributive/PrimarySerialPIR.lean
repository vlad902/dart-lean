module

public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.RingProperties.P_28.Def

@[expose] public section

universe u

namespace DartLean

/-! # A left Artinian primary left serial ring is a left principal ideal ring

This is the converse half of Asano's theorem in the primary case (N. C. Norton, *Generalizations
of the theory of quasi-Frobenius rings*, PhD thesis, University of Warwick (1975), p. 78), proved
one-sidedly and elementwise, without matrix units or Morita theory.

Write `R = R e₁ ⊕ ⋯ ⊕ R eₙ` with `R eᵢ` uniserial (`P_77.left`), and `J = J(R)`.  By induction on
`k`, every left ideal `N ≤ R (e₁ + ⋯ + eₖ)` is `R x` with `(e₁ + ⋯ + eₖ) x = x`.  In the step, with
`e = eₖ` and `g = e₁ + ⋯ + eₖ₋₁`:

* `N e ≤ R e` is a submodule of a uniserial Noetherian module, hence cyclic, `N e = R z` with
  `z = y e`, `y ∈ N` (`exists_eq_span_of_chain`); if `z ≠ 0`, the top `R z / J z ≅ R / topKer z` is
  simple, being semisimple with a chain of submodules (`isMaximal_topKer_of_chain`);
* *primary* (`R ⧸ J` simple) makes `e R ⊄ topKer z`: the largest two-sided ideal inside
  `topKer z` is `J`, which does not contain `e ≠ 0` (`exists_mul_notMem_of_isSimpleRing`); so some
  `c = e r` has `R c z = R z` (`exists_mul_mul_eq_of_isMaximal_topKer`);
* with `y' = c y` (so `e y' = y'`) and `N ∩ {n | n e = 0} = R x'`, `g x' = x'` (induction), the
  element `x = y' + x'` satisfies `e x = y'`, `g x = x'`, and generates `N`.

Without primary the statement fails: upper triangular `2 × 2` matrices over a field are serial and
Artinian but not a left principal ideal ring. -/

namespace PrimarySerialPIR

open PIRSerial

variable {R : Type u} [Ring R]

/-- A Noetherian left ideal whose left subideals form a chain is principal. -/
theorem exists_eq_span_of_chain [IsNoetherianRing R] (P : Ideal R)
    (hch : ∀ A B : Ideal R, A ≤ P → B ≤ P → A ≤ B ∨ B ≤ A) :
    ∃ z ∈ P, P = Ideal.span {z} := by
  let S : Set (Ideal R) := {Q | ∃ z ∈ P, Q = Ideal.span {z}}
  obtain ⟨Q, ⟨z, hzP, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S
      ⟨_, 0, P.zero_mem, rfl⟩
  have hzle : Ideal.span {z} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hzP
  refine ⟨z, hzP, le_antisymm (fun p hp => ?_) hzle⟩
  have hple : Ideal.span {p} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hp
  rcases hch _ _ hple hzle with h | h
  · exact h (Ideal.mem_span_singleton_self p)
  · rcases h.lt_or_eq with h' | h'
    · exact absurd h' (hmax _ ⟨p, hp, rfl⟩)
    · exact h' ▸ Ideal.mem_span_singleton_self p

/-- **Uniserial tops are simple.**  If `z ≠ 0` lies in a left ideal `R e` whose subideals form a
chain and `R ⧸ J` is semisimple, then `topKer z` is a maximal left ideal, i.e. the top
`R z / J z` is simple. -/
theorem isMaximal_topKer_of_chain [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {e z : R}
    (hz0 : z ≠ 0) (hze : z * e = z)
    (hch : ∀ A B : Ideal R, A ≤ Ideal.span {e} → B ≤ Ideal.span {e} → A ≤ B ∨ B ≤ A) :
    (topKer z).IsMaximal := by
  set L := topKer z with hLdef
  have hL : L ≠ ⊤ := fun h => hz0 (eq_zero_of_one_mem_topKer (show (1 : R) ∈ L by
    rw [h]; exact Submodule.mem_top))
  -- `R ⧸ L` is killed by `J`, hence semisimple
  have htors : Module.IsTorsionBySet R (R ⧸ L) (Ring.jacobson R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    intro m i hi
    exact jacobson_le_topKer z ((Ring.jacobson R).mul_mem_right m hi)
  let _ := htors.module
  have hss : IsSemisimpleModule R (R ⧸ L) :=
    (htors.semilinearMap.isSemisimpleModule_iff_of_bijective Function.bijective_id).2
      inferInstance
  -- left ideals above `L` form a chain
  have hsub : ∀ C : Ideal R, Submodule.map (LinearMap.toSpanSingleton R R z) C ≤ Ideal.span {e} := by
    intro C x hx
    obtain ⟨c, -, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← hze, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
  have hback : ∀ A B : Ideal R, L ≤ B → Submodule.map (LinearMap.toSpanSingleton R R z) A ≤
      Submodule.map (LinearMap.toSpanSingleton R R z) B → A ≤ B := by
    intro A B hB hAB a ha
    obtain ⟨b, hb, hba⟩ := Submodule.mem_map.mp
      (hAB (Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton R R z) ha))
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hba
    have hab : a - b ∈ L := mem_topKer_of_mul_eq_zero (by rw [sub_mul, hba, sub_self])
    simpa using B.add_mem (hB hab) hb
  have hchain : ∀ A B : Ideal R, L ≤ A → L ≤ B → A ≤ B ∨ B ≤ A := by
    intro A B hA hB
    rcases hch _ _ (hsub A) (hsub B) with h | h
    · exact Or.inl (hback A B hB h)
    · exact Or.inr (hback B A hA h)
  rw [Ideal.isMaximal_def]
  refine ⟨hL, fun A hLA => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isCompl (Submodule.map L.mkQ A)
  have hLQ : L ≤ Submodule.comap L.mkQ Q := by
    intro x hx
    change L.mkQ x ∈ Q
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
    exact Q.zero_mem
  rcases hchain _ _ hLA.le hLQ with h | h
  · exfalso
    have hP : Submodule.map L.mkQ A ≤ Q := Submodule.map_le_iff_le_comap.mpr h
    have hbot : Submodule.map L.mkQ A = ⊥ := by
      rw [← inf_eq_left.mpr hP, hQ.inf_eq_bot]
    have : A ≤ L := by
      rw [← Submodule.ker_mkQ L]
      exact LinearMap.le_ker_iff_map.mpr hbot
    exact hLA.not_ge this
  · have hQP : Q ≤ Submodule.map L.mkQ A := by
      rw [← Submodule.map_comap_eq_of_surjective L.mkQ_surjective Q]
      exact Submodule.map_mono h
    have htop : Submodule.map L.mkQ A = ⊤ := by
      rw [← sup_eq_left.mpr hQP, hQ.sup_eq_top]
    have := congrArg (Submodule.comap L.mkQ) htop
    rwa [Submodule.comap_map_mkQ, sup_eq_right.mpr hLA.le, Submodule.comap_top] at this

/-- **Primary step.**  If `R ⧸ J` is a simple ring, `e ≠ 0` is idempotent and `L ⊇ J` is a
proper left ideal, then `e R ⊄ L`: the largest two-sided ideal in `L` is `J`. -/
theorem exists_mul_notMem_of_isSimpleRing (hs : IsSimpleRing (R ⧸ Ring.jacobson R)) {e : R}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) {L : Ideal R} (hJL : Ring.jacobson R ≤ L)
    (hL : L ≠ ⊤) : ∃ r : R, e * r ∉ L := by
  by_contra hcon
  push Not at hcon
  let I : Ideal R :=
    { carrier := {a | ∀ r, a * r ∈ L}
      add_mem' := fun ha hb r => by rw [add_mul]; exact L.add_mem (ha r) (hb r)
      zero_mem' := fun r => by rw [zero_mul]; exact L.zero_mem
      smul_mem' := fun c a ha r => by
        rw [smul_eq_mul, mul_assoc]; exact L.mul_mem_left c (ha r) }
  have heI : e ∈ I := hcon
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have htwo : (I.map π).IsTwoSided := by
    refine ⟨fun b ha => ?_⟩
    obtain ⟨a, haI, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp ha
    obtain ⟨b, rfl⟩ := hπ b
    rw [← map_mul]
    refine Ideal.mem_map_of_mem π fun r => ?_
    rw [mul_assoc]
    exact haI (b * r)
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hs).2 _ htwo with h | h
  · have : π e ∈ I.map π := Ideal.mem_map_of_mem π heI
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    apply he0
    refine (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson this).mul_right_eq_zero.mp ?_
    rw [sub_mul, one_mul, he.eq, sub_self]
  · have : (1 : R ⧸ Ring.jacobson R) ∈ I.map π := h ▸ Submodule.mem_top
    obtain ⟨a, ha, hae⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp this
    apply hL
    rw [Ideal.eq_top_iff_one]
    have h1 : a ∈ L := by simpa using ha 1
    have h2 : 1 - a ∈ Ring.jacobson R :=
      Ideal.Quotient.eq.mp (by rw [map_one, hae])
    simpa using L.add_mem (hJL h2) h1

/-- If the top of `R z` is simple and `c ∉ topKer z`, then `c z` generates `R z`. -/
theorem exists_mul_mul_eq_of_isMaximal_topKer {z c : R} (hmax : (topKer z).IsMaximal)
    (hc : c ∉ topKer z) : ∃ s : R, s * (c * z) = z := by
  have hsup : topKer z ⊔ Ideal.span {c} = ⊤ := by
    refine (Ideal.isMaximal_def.mp hmax).2 _ (lt_of_le_of_ne le_sup_left fun h => hc ?_)
    rw [h]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self c)
  have h1 : (1 : R) ∈ topKer z ⊔ Ideal.span {c} := hsup ▸ Submodule.mem_top
  obtain ⟨l, hl, t, ht, hlt⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  obtain ⟨j, hj, hjl⟩ := hl
  obtain ⟨b, hb⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj).exists_left_inv
  refine ⟨b * s, ?_⟩
  have hz : (1 - j) * z = s * (c * z) := by
    have : z = l * z + s * c * z := by rw [← add_mul, hlt, one_mul]
    rw [sub_mul, one_mul, ← hjl, ← mul_assoc]
    nth_rewrite 1 [this]
    abel
  rw [mul_assoc, ← hz, ← mul_assoc, hb, one_mul]

variable [IsSemisimpleRing (R ⧸ Ring.jacobson R)] [IsNoetherianRing R]

/-- **The induction.**  For a finite orthogonal family of idempotents `c l` (`l ∈ s`) with
uniserial `R (c l)` and `R ⧸ J` simple, every left ideal `N ≤ R g`, `g = ∑_{l ∈ t} c l`, `t ⊆ s`,
is `R x` with `g x = x`. -/
theorem exists_span_eq_of_sum (hs : IsSimpleRing (R ⧸ Ring.jacobson R)) {ι : Type*} (c : ι → R)
    (s : Finset ι) (hidem : ∀ l ∈ s, IsIdempotentElem (c l))
    (horth : ∀ l ∈ s, ∀ k ∈ s, k ≠ l → c l * c k = 0)
    (hch : ∀ l ∈ s, ∀ A B : Ideal R, A ≤ Ideal.span {c l} → B ≤ Ideal.span {c l} →
      A ≤ B ∨ B ≤ A) (t : Finset ι) (hts : t ⊆ s) :
    ∀ N : Ideal R, (∀ n ∈ N, n * ∑ l ∈ t, c l = n) →
      ∃ x ∈ N, N = Ideal.span {x} ∧ (∑ l ∈ t, c l) * x = x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro N hN
    refine ⟨0, N.zero_mem, ?_, by simp⟩
    rw [Ideal.span_singleton_eq_bot.mpr rfl, eq_bot_iff]
    intro n hn
    have := hN n hn
    rw [Finset.sum_empty, mul_zero] at this
    rw [Submodule.mem_bot, ← this]
  | insert a t hat ih =>
    intro N hN
    have has : a ∈ s := hts (Finset.mem_insert_self a t)
    have hts' : t ⊆ s := (Finset.subset_insert a t).trans hts
    set e := c a with he_def
    set g := ∑ l ∈ t, c l with hg_def
    have hsum : ∑ l ∈ insert a t, c l = e + g := Finset.sum_insert hat
    rw [hsum] at hN ⊢
    have heid : IsIdempotentElem e := hidem a has
    have heg : e * g = 0 := by
      rw [hg_def, Finset.mul_sum]
      refine Finset.sum_eq_zero fun l hl => horth a has l (hts' hl) ?_
      rintro rfl; exact hat hl
    have hge : g * e = 0 := by
      rw [hg_def, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l hl => horth l (hts' hl) a has ?_
      rintro rfl; exact hat hl
    -- `n ∈ N` with `n e = 0` satisfies `n g = n`
    have hNg : ∀ n ∈ N, n * e = 0 → n * g = n := by
      intro n hn hne
      have := hN n hn
      rwa [mul_add, hne, zero_add] at this
    -- `N e` is a cyclic submodule of the uniserial `R e`
    let Ne : Ideal R := Submodule.map (LinearMap.mulRight R e) N
    have hNe : Ne ≤ Ideal.span {e} := by
      intro x hx
      obtain ⟨n, -, rfl⟩ := Submodule.mem_map.mp hx
      exact Ideal.mul_mem_left _ n (Ideal.mem_span_singleton_self e)
    obtain ⟨z, hzNe, hzspan⟩ := exists_eq_span_of_chain Ne fun A B hA hB =>
      hch a has A B (hA.trans hNe) (hB.trans hNe)
    obtain ⟨y, hyN, hyz⟩ := Submodule.mem_map.mp hzNe
    simp only [LinearMap.mulRight_apply] at hyz
    have hmemNe : ∀ n ∈ N, ∃ r : R, r * z = n * e := fun n hn => by
      have : n * e ∈ Ne := Submodule.mem_map_of_mem (f := LinearMap.mulRight R e) hn
      rw [hzspan] at this
      exact Ideal.mem_span_singleton'.mp this
    by_cases hz0 : z = 0
    · -- `N e = 0`
      obtain ⟨x, hxN, hxspan, hgx⟩ := ih hts' N fun n hn => hNg n hn (by
        obtain ⟨r, hr⟩ := hmemNe n hn
        rw [← hr, hz0, mul_zero])
      refine ⟨x, hxN, hxspan, ?_⟩
      rw [add_mul, hgx, ← hgx, ← mul_assoc, heg, zero_mul, zero_add]
    · have hze : z * e = z := by rw [← hyz, mul_assoc, heid.eq]
      have hmax := isMaximal_topKer_of_chain hz0 hze (hch a has)
      have he0 : e ≠ 0 := by
        rintro h0; apply hz0; rw [← hyz, h0, mul_zero]
      obtain ⟨r, hr⟩ := exists_mul_notMem_of_isSimpleRing hs heid he0 (jacobson_le_topKer z)
        hmax.ne_top
      obtain ⟨s', hs'⟩ := exists_mul_mul_eq_of_isMaximal_topKer hmax hr
      set y' := e * r * y with hy'
      have hy'N : y' ∈ N := N.mul_mem_left _ hyN
      have hey' : e * y' = y' := by rw [hy', ← mul_assoc, ← mul_assoc, heid.eq]
      have hy'e : y' * e = e * r * z := by rw [hy', mul_assoc, hyz]
      -- the kernel part
      let N' : Ideal R := N ⊓ LinearMap.ker (LinearMap.mulRight R e)
      have hN'mem : ∀ n, n ∈ N' ↔ n ∈ N ∧ n * e = 0 := fun n => by
        simp [N', LinearMap.mem_ker]
      obtain ⟨x', hx'N', hx'span, hgx'⟩ := ih hts' N' fun n hn =>
        hNg n ((hN'mem n).mp hn).1 ((hN'mem n).mp hn).2
      have hx'N : x' ∈ N := ((hN'mem x').mp hx'N').1
      set x := y' + x' with hx
      have hex : e * x = y' := by
        rw [hx, mul_add, hey', ← hgx', ← mul_assoc, heg, zero_mul, add_zero]
      have hgx : g * x = x' := by
        rw [hx, mul_add, hgx', ← hey', ← mul_assoc, hge, zero_mul, zero_add]
      refine ⟨x, N.add_mem hy'N hx'N, le_antisymm (fun n hn => ?_) ?_, ?_⟩
      · obtain ⟨r1, hr1⟩ := hmemNe n hn
        set w := n - r1 * s' * y' with hw
        have hwN : w ∈ N := N.sub_mem hn (N.mul_mem_left _ hy'N)
        have hwe : w * e = 0 := by
          rw [hw, sub_mul, ← hr1, mul_assoc (r1 * s'), hy'e, mul_assoc r1, hs', sub_self]
        have hwN' : w ∈ N' := (hN'mem w).mpr ⟨hwN, hwe⟩
        rw [hx'span] at hwN'
        obtain ⟨r2, hr2⟩ := Ideal.mem_span_singleton'.mp hwN'
        have : n = (r2 * g + r1 * s' * e) * x := by
          rw [add_mul, mul_assoc, hgx, mul_assoc (r1 * s'), hex, hr2, hw, sub_add_cancel]
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
      · exact (Ideal.span_singleton_le_iff_mem N).mpr (N.add_mem hy'N hx'N)
      · rw [add_mul, hex, hgx]

/-- **Left Artinian ∧ primary ∧ left serial ⟹ left principal ideal ring.** -/
theorem isPrincipalIdealRing_of_P_77_left (h28 : P_28 R) (h77 : P_77.left R) :
    IsPrincipalIdealRing R := by
  obtain ⟨ι, f, hind, hsup, hch⟩ := h77
  obtain ⟨s, c, hcmem, hsum, hidem, horth⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hind hsup
  have hle : ∀ l ∈ s, Ideal.span {c l} ≤ f l := fun l hl =>
    (Ideal.span_singleton_le_iff_mem _).mpr (hcmem l hl)
  have key := exists_span_eq_of_sum h28.2 c s (fun l hl => hidem l hl)
    (fun l hl k _ hkl => horth l hl k hkl)
    (fun l hl A B hA hB => hch l A B (hA.trans (hle l hl)) (hB.trans (hle l hl))) s le_rfl
  refine ⟨fun N => ?_⟩
  obtain ⟨x, -, hx, -⟩ := key N fun n _ => by rw [hsum, mul_one]
  exact ⟨x, hx⟩

end PrimarySerialPIR

end DartLean
