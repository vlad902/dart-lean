module

public import DartLean.Slop.Completion.LinearCompactSubdirect
public import DartLean.Slop.Completion.LinearCompactACCP

@[expose] public section

/-! # Subdirectly irreducible quotients of principally injective local rings

In a principally injective local ring every two nonzero ideals meet. For each
nonzero `w`, the sum of the annihilators of scalars `t` with `t * w ≠ 0`
contains an ideal maximal for excluding `w`. The corresponding quotient has
a least nonzero ideal. We use Ánh's theorem on the self-injectivity of linearly
compact subdirectly irreducible commutative rings to extend maps on those quotients.
-/

namespace DartLean.AlmostMaximalSelfInjective

open IsLocalRing

universe u

variable {R : Type u} [CommRing R]

private theorem uniform [IsLocalRing R] (hp : P_95.left R) {I J : Ideal R}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := by
  intro hij
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hd : ∀ {x : R}, x ∈ I → x ∈ J → x = 0 := by
    intro x hxi hxj
    have hx : x ∈ I ⊓ J := ⟨hxi, hxj⟩
    simpa [hij] using hx
  obtain ⟨s, hs⟩ := (P_95_iff R).mp hp (a + b) a fun t ht => by
    rw [mul_add] at ht
    exact hd (I.mul_mem_left _ ha) (eq_neg_of_add_eq_zero_left ht ▸ J.neg_mem (J.mul_mem_left _ hb))
  have hs₁ : s * b = (1 - s) * a := by
    rw [mul_comm (a + b), mul_add] at hs
    linear_combination -hs
  have hsb := hd (hs₁ ▸ I.mul_mem_left _ ha) (J.mul_mem_left _ hb)
  have hsa : (1 - s) * a = 0 := hs₁.symm.trans hsb
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show s + (1 - s) = 1 by ring) with hu | hu
  · exact hb0 ((hu.mul_right_eq_zero).mp hsb)
  · exact ha0 ((hu.mul_right_eq_zero).mp hsa)

/-- A finite family of nonzero ideals has a common nonzero element. -/
private theorem common_nonzero [IsLocalRing R] (hp : P_95.left R) {ι : Type*}
    (s : Finset ι) (I : ι → Ideal R) (hI : ∀ i ∈ s, I i ≠ ⊥) :
    ∃ w : R, w ≠ 0 ∧ ∀ i ∈ s, w ∈ I i := by
  classical
  have hne : s.inf I ≠ ⊥ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.inf_insert]
      exact uniform hp (hI i (Finset.mem_insert_self _ _))
        (ih fun j hj => hI j (Finset.mem_insert_of_mem hj))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨w, hw0, fun i hi => (Finset.inf_le hi : s.inf I ≤ I i) hw⟩

private def cut [IsLocalRing R] (w : R) : Ideal R :=
  ⨆ t : {t : R // t ∈ maximalIdeal R ∧ t * w ≠ 0}, leftAnnihilator {(t : R)}

private theorem cut_le [IsLocalRing R] {w v : R} (hwv : w ∈ Ideal.span {v}) :
    cut w ≤ cut v := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hwv
  refine iSup_le fun t => le_iSup_of_le ⟨(t : R), t.property.1, fun h => t.property.2 ?_⟩ le_rfl
  calc (t : R) * (c * v) = c * ((t : R) * v) := by ring
    _ = 0 := by rw [h, mul_zero]

private theorem mem_span_of_not_mem_cut [IsLocalRing R] (hp : P_95.left R) {w r : R}
    (hr : r ∉ cut w) : w ∈ Ideal.span {r} := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ zero_mem _)
  refine Ideal.mem_span_singleton'.mpr ?_
  obtain ⟨s, hs⟩ := (P_95_iff R).mp hp r w fun t ht => by
    by_contra htw
    have ht' : t ∈ maximalIdeal R := (mem_maximalIdeal _).mpr fun hu =>
      hr0 ((hu.mul_right_eq_zero).mp ht)
    exact hr (le_iSup (fun t : {t : R // t ∈ maximalIdeal R ∧ t * w ≠ 0} =>
      leftAnnihilator {(t : R)}) ⟨t, ht', htw⟩
      (mem_leftAnnihilator_singleton.mpr (mul_comm t r ▸ ht)))
  exact ⟨s, (mul_comm s r).trans hs.symm⟩

private theorem quotient_monolith {Q : Ideal R} {w : R}
    (hw : w ∉ Q) (hQ : ∀ B : Ideal R, Q ≤ B → w ∉ B → B = Q) :
    P_178 (R ⧸ Q) := by
  classical
  let f := Ideal.Quotient.mk Q
  have hf : f w ≠ 0 := fun h => hw (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hspan : ∀ A : Ideal (R ⧸ Q), A ≠ ⊥ → Ideal.span {f w} ≤ A := by
    intro A hA
    rw [Ideal.span_singleton_le_iff_mem]
    by_contra h
    apply hA
    have he := hQ (A.comap f) (by
      intro x hx
      change f x ∈ A
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem _) h
    rw [← Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective A, he, Ideal.map_quotient_self]
  exact ⟨(Ideal.span {f w}).toTwoSided, fun h => hf (by
    have hz : f w ∈ (Ideal.span {f w}).toTwoSided :=
      Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self _)
    rw [h] at hz
    rwa [TwoSidedIdeal.mem_bot] at hz), fun A hA => by
    intro x hx
    apply hspan A.asIdeal (fun h => hA (by
      ext z
      rw [TwoSidedIdeal.mem_bot]
      change (z ∈ A.asIdeal ↔ z = 0)
      rw [h, Ideal.mem_bot]))
    exact Ideal.mem_toTwoSided.mp hx⟩

/-- Subdirectly irreducible quotients suffice to extend maps from ideals once their defining
ideals refine a directed family of congruences with intersection zero. -/
theorem injective_of_directed_quotients (hlc : IsLinearlyCompact R R)
    {ι : Type*} [Nonempty ι] (D : ι → Ideal R) (hD : Directed (· ≥ ·) D)
    (hzero : (⨅ i, D i) = ⊥) (hQ : ∀ i, ∃ Q : Ideal R, Q ≤ D i ∧ P_178 (R ⧸ Q))
    (hp : P_95.left R) : P_80.left R := by
  classical
  refine Module.Baer.injective fun I g => ?_
  have hpoint (x : I) : ∃ c : R, g x = (x : R) * c :=
    (P_95_iff R).mp hp x (g x) fun t ht => by
      have h : t • x = 0 := Subtype.ext ht
      simpa [smul_eq_mul] using congrArg g h
  have hsol : ∀ i, ∃ c : R, ∀ x : I, g x - (x : R) * c ∈ D i := by
    intro i
    obtain ⟨Q, hQD, hsi⟩ := hQ i
    let f := Ideal.Quotient.mk Q
    have hQlc := hlc.quotient Q
    have hinj := LinearCompactSubdirect.injective_of_P_170_of_P_178 hQlc hsi
    let a : I →ₗ[R] R ⧸ Q := (Q.mkQ : R →ₗ[R] R ⧸ Q).comp I.subtype
    let b : I →ₗ[R] R ⧸ Q := (Q.mkQ : R →ₗ[R] R ⧸ Q).comp g
    have hab : LinearMap.ker a ≤ LinearMap.ker b := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      change f (x : R) = 0 at hx
      change f (g x) = 0
      obtain ⟨c, hc⟩ := hpoint x
      rw [hc, map_mul, hx, zero_mul]
    let J : Ideal (R ⧸ Q) := I.map f
    let a' : I →ₗ[R] J :=
      { toFun := fun x => ⟨a x, Ideal.mem_map_of_mem f x.property⟩
        map_add' := fun x y => Subtype.ext (a.map_add x y)
        map_smul' := fun r x => Subtype.ext (a.map_smul r x) }
    have ha' : Function.Surjective a' := by
      intro x
      obtain ⟨r, hr, he⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mp x.property
      exact ⟨⟨r, hr⟩, Subtype.ext he⟩
    let gR : J →ₗ[R] R ⧸ Q := a'.liftOfSurjective ha' ⟨b, fun x hx => hab (LinearMap.mem_ker.mpr
      (congrArg Subtype.val (LinearMap.mem_ker.mp hx)))⟩
    let gQ : J →ₗ[R ⧸ Q] R ⧸ Q :=
      gR.extendScalarsOfSurjective (R := R) (S := R ⧸ Q) Ideal.Quotient.mk_surjective
    obtain ⟨G, hG⟩ := (Module.Baer.iff_injective.mpr hinj) J gQ
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (G 1)
    refine ⟨c, fun x => hQD (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
    have h := hG (f x) (Ideal.mem_map_of_mem f x.property)
    change G (f x) = gR (a' x) at h
    rw [LinearMap.equivOfSurjective_apply] at h
    have hmul : G (f x) = f x * G 1 := by rw [← smul_eq_mul, ← map_smul]; simp
    rw [map_sub, map_mul, hc, ← hmul, h]
    exact sub_self _
  choose c hc using hsol
  let A (p : ι × I) : Ideal R := Submodule.comap (LinearMap.mulLeft R (p.2 : R)) (D p.1)
  have hA (p : ι × I) (s : R) (hs : g p.2 - (p.2 : R) * s ∈ D p.1) :
      s - c p.1 ∈ A p := by
    change (p.2 : R) * (s - c p.1) ∈ D p.1
    rw [mul_sub, ← sub_sub_sub_cancel_left]
    exact (D p.1).sub_mem (hc p.1 p.2) hs
  obtain ⟨s, hs⟩ := hlc.system A (fun p => c p.1) fun F => by
    obtain ⟨j, hj⟩ := LinearCompactSubdirect.exists_le_of_finset hD (F.image Prod.fst)
    exact ⟨c j, fun p hp' => hA p (c j)
      (hj p.1 (Finset.mem_image_of_mem Prod.fst hp') (hc j p.2))⟩
  refine ⟨LinearMap.toSpanSingleton R R s, fun x hx => ?_⟩
  have hg' : g ⟨x, hx⟩ - x * s ∈ ⨅ i, D i := (Submodule.mem_iInf _).mpr fun i => by
    have hm := hs (i, ⟨x, hx⟩)
    change x * (s - c i) ∈ D i at hm
    have he : g ⟨x, hx⟩ - x * s = (g ⟨x, hx⟩ - x * c i) - x * (s - c i) := by ring
    rw [he]
    exact (D i).sub_mem (hc i ⟨x, hx⟩) hm
  rw [hzero, Submodule.mem_bot, sub_eq_zero] at hg'
  exact hg'.symm


private structure CutStage (D : Ideal R) (n : ℕ) where
  y : ℕ → R
  sep : ℕ → R
  q : R
  productive : ∃ d ∈ D, q * d ≠ 0
  kills_old : ∀ i < n, q * y i = 0
  detects : ∀ i < n, sep i * y i ≠ 0
  separates : ∀ i < n, ∀ j < n, i ≠ j → sep i * y j = 0

private theorem next_stage [IsLocalRing R] (hp : P_95.left R) {D : Ideal R}
    (hD : ∀ w : R, w ≠ 0 → D ≤ cut w) {n : ℕ} (X : CutStage D n) :
    ∃ Y : CutStage D (n + 1), ∀ i < n, Y.y i = X.y i := by
  classical
  obtain ⟨d, hd, hd0⟩ := X.productive
  let L : Option (Fin n) → Ideal R := fun i =>
    Ideal.span {i.elim (X.q * d) (fun i => X.sep i * X.y i)}
  obtain ⟨w, hw, hwL⟩ := common_nonzero hp (Finset.univ : Finset (Option (Fin n))) L (by
    rintro (_ | i) _
    · exact mt Ideal.span_singleton_eq_bot.mp hd0
    · exact mt Ideal.span_singleton_eq_bot.mp (X.detects i i.isLt))
  have hnot : ¬ cut w ≤ leftAnnihilator {X.q} := fun h =>
    hd0 (mul_comm d X.q ▸ mem_leftAnnihilator_singleton.mp (h (hD w hw hd)))
  have ht : ∃ t : R, t ∈ maximalIdeal R ∧ t * w ≠ 0 ∧
      ∃ y : R, t * y = 0 ∧ X.q * y ≠ 0 := by
    by_contra! h
    apply hnot
    refine iSup_le fun t y hy => mem_leftAnnihilator_singleton.mpr ?_
    have := h t t.property.1 t.property.2 y
      (mul_comm y t ▸ mem_leftAnnihilator_singleton.mp hy)
    simpa [mul_comm] using this
  obtain ⟨t, -, htw, y, hty, hqy⟩ := ht
  have preserve : ∀ i : Option (Fin n), t * i.elim (X.q * d)
      (fun i => X.sep i * X.y i) ≠ 0 := by
    intro i hi
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hwL i (Finset.mem_univ _))
    apply htw
    rw [← hc, mul_left_comm, hi, mul_zero]
  let Y : CutStage D (n + 1) :=
    { y := Function.update X.y n y
      sep := fun i => if i = n then X.q else t * X.sep i
      q := t * X.q
      productive := ⟨d, hd, by simpa [mul_assoc] using preserve none⟩
      kills_old := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · simpa [mul_assoc, mul_comm t X.q] using congrArg (X.q * ·) hty
        · rw [Function.update_of_ne (Nat.ne_of_lt hi'), mul_assoc, X.kills_old i hi', mul_zero]
      detects := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · simpa using hqy
        · simpa [Nat.ne_of_lt hi', mul_assoc] using preserve (some ⟨i, hi'⟩)
      separates := fun i hi j hj hij => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he | hi'
        · subst i
          have hj' : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hij.symm
          simpa [Nat.ne_of_lt hj'] using X.kills_old j hj'
        · simp only [Nat.ne_of_lt hi', ite_false]
          rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj'
          · rw [Function.update_self, mul_right_comm, hty, zero_mul]
          · rw [Function.update_of_ne (Nat.ne_of_lt hj'), mul_assoc,
              X.separates i hi' j hj' hij, mul_zero] }
  exact ⟨Y, fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _⟩


private theorem not_irredundant (hlc : IsLinearlyCompact R R) (y : ℕ → R)
    (hy : ∀ i, y i ∉ Ideal.span (y '' {j | j ≠ i})) : False := by
  classical
  let I : Ideal R := Ideal.span (Set.range y)
  let Y (i : ℕ) : I := ⟨y i, Ideal.subset_span ⟨i, rfl⟩⟩
  let A (i : ℕ) : Submodule R I :=
    Submodule.comap I.subtype (Ideal.span (y '' {j | j ≠ i}))
  obtain ⟨z, hz⟩ := (hlc.of_le I).system A Y fun F => by
    refine ⟨∑ j ∈ F, Y j, fun i hi => ?_⟩
    rw [← Finset.sum_erase_add _ _ hi, add_sub_cancel_right]
    exact Submodule.sum_mem _ fun j hj =>
      Ideal.subset_span ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩
  obtain ⟨F, hF, hzF⟩ := Submodule.mem_span_finite_of_mem_span z.property
  choose j hj using fun a : F => hF a.property
  let i := (F.attach.image j).sup id + 1
  have hz' : (z : R) ∈ Ideal.span (y '' {j | j ≠ i}) :=
    (Ideal.span_mono fun a ha => by
      refine ⟨j ⟨a, ha⟩, ?_, hj ⟨a, ha⟩⟩
      exact Nat.ne_of_lt (Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.mem_image_of_mem j (Finset.mem_attach F ⟨a, ha⟩))))) hzF
  apply hy i
  have hzi : (z : R) - y i ∈ Ideal.span (y '' {j | j ≠ i}) := hz i
  simpa using sub_mem hz' hzi

private theorem iInf_cut [IsLocalRing R] (hlc : IsLinearlyCompact R R) (hp : P_95.left R) :
    (⨅ w : {w : R // w ≠ 0}, cut (w : R)) = ⊥ := by
  classical
  let D := ⨅ w : {w : R // w ≠ 0}, cut (w : R)
  by_contra hne
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hD (w : R) (hw : w ≠ 0) : D ≤ cut w := iInf_le (fun w : {w : R // w ≠ 0} => cut (w : R)) ⟨w, hw⟩
  let nxt {n : ℕ} (X : CutStage D n) : CutStage D (n + 1) :=
    (next_stage hp hD X).choose
  let X : (n : ℕ) → CutStage D n := fun n => Nat.rec
    ⟨fun _ => 0, fun _ => 0, 1, ⟨d, hd, by simpa⟩,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩ (fun _ x => nxt x) n
  let y (i : ℕ) : R := (X (i + 1)).y i
  have hstable (i n : ℕ) (hin : i < n) : (X n).y i = y i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hin)
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : i < i + 1 + k := by omega
      exact ((next_stage hp hD (X (i + 1 + k))).choose_spec i hlt).trans (ih hlt)
  apply not_irredundant hlc y
  intro i hi
  obtain ⟨F, hF, hiF⟩ := (Submodule.mem_span_finite_of_mem_span hi)
  choose ind hind hval using (fun a : F => hF a.property)
  let n := max (i + 1) ((F.attach.image ind).sup id + 1)
  have hin : i < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let r := (X n).sep i
  have hz : y i ∈ leftAnnihilator {r} := (Ideal.span_le.mpr (fun z hz => by
    let j := ind ⟨z, hz⟩
    have hj : j < n := lt_of_lt_of_le (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem ind (Finset.mem_attach F ⟨z, hz⟩))))
      (le_max_right _ _)
    have hji : j ≠ i := hind ⟨z, hz⟩
    have hh := (X n).separates i hin j hj hji.symm
    rw [hstable j n hj, hval ⟨z, hz⟩] at hh
    exact mem_leftAnnihilator_singleton.mpr (mul_comm r z ▸ hh))) hiF
  exact (X n).detects i hin (by
    rw [hstable i n hin, mul_comm]
    exact mem_leftAnnihilator_singleton.mp hz)

/-- Linearly compact principally injective commutative local rings are self-injective. -/
theorem local_injective [IsLocalRing R] (hlc : IsLinearlyCompact R R) (hp : P_95.left R) :
    P_80.left R := by
  classical
  let ι := {w : R // w ≠ 0}
  let D : ι → Ideal R := fun w => cut (w : R)
  have : Nonempty ι := ⟨⟨1, one_ne_zero⟩⟩
  have hD : Directed (· ≥ ·) D := by
    intro i j
    obtain ⟨w, ⟨hwi, hwj⟩, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (uniform hp (mt Ideal.span_singleton_eq_bot.mp i.property) (mt Ideal.span_singleton_eq_bot.mp j.property))
    exact ⟨⟨w, hw⟩, cut_le hwi, cut_le hwj⟩
  refine injective_of_directed_quotients hlc D hD (iInf_cut hlc hp) ?_ hp
  intro w
  obtain ⟨Q, hQ, hmax⟩ := LCACCP.exists_maximal_not_mem w.property
  refine ⟨Q, fun r hr => ?_, quotient_monolith hQ hmax⟩
  by_contra h
  exact hQ ((Ideal.span_singleton_le_iff_mem Q).mpr hr (mem_span_of_not_mem_cut hp h))

end DartLean.AlmostMaximalSelfInjective

