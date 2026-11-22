module

public import DartLean.Slop.Injectivity.UtumiAnnihilatorSplitting


@[expose] public section

universe u

namespace DartLean

/-! # Regular CS rings whose socle has semisimple quotient; corners with full socle

* `CSRegSocle.isSemisimpleRing_of_quotient_socle` — **a von Neumann regular left CS ring `S`
  with `S ⧸ soc(S)` semisimple is semisimple.**  This is Utumi's socle argument
  (`socle_eq_top_of_isCSRing_of_semiArtinian`, `UtumiAnnihilatorSplitting.lean`) with its
  semi-Artinian hypothesis used only at `N = soc S` and its essential-socle hypothesis derived:
  both follow from `S ⧸ soc S` being semisimple (`exists_cover_socle`,
  `isEssential_socle_of_quotient`).
* `CSRegSocle.mem_socle_of_isSemisimpleRing_corner` — in a regular ring, an idempotent `f` whose
  corner `f S f` is a semisimple ring lies in the (left) socle: every minimal left ideal of
  `f S f` generates minimal left ideals of `S`.
-/

namespace CSRegSocle

variable {S : Type u} [Ring S]

/-- In a semisimple ring every nonzero left ideal contains a minimal one. -/
theorem exists_atom_le {T : Type u} [Ring T] [IsSemisimpleRing T] {m : Ideal T} (hm : m ≠ ⊥) :
    ∃ a : Ideal T, IsAtom a ∧ a ≤ m :=
  (eq_bot_or_exists_atom_le m).resolve_left hm

/-- A minimal left ideal `m` with `0 ≠ z ∈ m` is `S z`. -/
theorem span_eq_of_isAtom {T : Type u} [Ring T] {m : Ideal T} (hm : IsAtom m) {z : T}
    (hz : z ∈ m) (hz0 : z ≠ 0) : Ideal.span {z} = m :=
  (hm.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hz)).resolve_left
    (fun h => hz0 (Ideal.span_singleton_eq_bot.mp h))

/-- A left ideal `V ≠ 0` with `V ≤ S v` for every nonzero `v ∈ V` is a minimal left ideal. -/
theorem isAtom_of_forall {T : Type u} [Ring T] {V : Ideal T} (hV : V ≠ ⊥)
    (h : ∀ v ∈ V, v ≠ 0 → V ≤ Ideal.span {v}) : IsAtom V := by
  refine ⟨hV, fun W hW => ?_⟩
  by_contra hW0
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  exact hW.ne (le_antisymm hW.le ((h w (hW.le hwW) hw0).trans
    ((Ideal.span_singleton_le_iff_mem _).mpr hwW)))

variable [IsSemisimpleRing (S ⧸ Ring.socle S)]

/-- `S ⧸ soc S` semisimple and `soc S ≠ ⊤` give a left ideal covering the socle. -/
theorem exists_cover_socle (hne : Ring.socle S ≠ ⊤) :
    ∃ M : Ideal S, Ring.socle S ≤ M ∧ M ≠ Ring.socle S ∧
      ∀ M' : Ideal S, Ring.socle S ≤ M' → M' ≤ M → M' = Ring.socle S ∨ M' = M := by
  set π := Ideal.Quotient.mk (Ring.socle S)
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have htop : (⊤ : Ideal (S ⧸ Ring.socle S)) ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_top_iff]
    intro x _
    have : π x ∈ (⊥ : Ideal (S ⧸ Ring.socle S)) := h ▸ Submodule.mem_top
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot _).mp this)
  obtain ⟨m, hm, -⟩ := exists_atom_le htop
  refine ⟨m.comap π, fun x hx => ?_, fun h => ?_, fun M' h1 h2 => ?_⟩
  · change π x ∈ m
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact m.zero_mem
  · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm.1
    obtain ⟨x, rfl⟩ := hsurj z
    have : x ∈ m.comap π := hz
    rw [h] at this
    exact hz0 (Ideal.Quotient.eq_zero_iff_mem.mpr this)
  · have hle : M'.map π ≤ m := Ideal.map_le_iff_le_comap.mpr h2
    rcases hm.le_iff.mp hle with h0 | h0
    · left
      refine le_antisymm (fun x hx => ?_) h1
      have : π x ∈ M'.map π := Ideal.mem_map_of_mem π hx
      rw [h0, Submodule.mem_bot] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    · right
      refine le_antisymm h2 (fun x hx => ?_)
      have : π x ∈ M'.map π := by rw [h0]; exact hx
      obtain ⟨x', hx', hxx'⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp this
      have hd : x - x' ∈ Ring.socle S :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxx', sub_self])
      have := M'.add_mem hx' (h1 hd)
      rwa [add_sub_cancel] at this

/-- `S ⧸ soc S` semisimple makes the socle essential. -/
theorem isEssential_socle_of_quotient :
    ∀ K : Ideal S, K ≠ ⊥ → Ring.socle S ⊓ K ≠ ⊥ := by
  intro K hK hdisj
  set π := Ideal.Quotient.mk (Ring.socle S)
  have hinj : ∀ v ∈ K, π v = 0 → v = 0 := by
    intro v hv h0
    have : v ∈ Ring.socle S ⊓ K := ⟨Ideal.Quotient.eq_zero_iff_mem.mp h0, hv⟩
    rw [hdisj] at this; exact (Submodule.mem_bot _).mp this
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hπx : π x ≠ 0 := fun h => hx0 (hinj x hxK h)
  obtain ⟨m, hm, hmle⟩ := exists_atom_le (m := Ideal.span {π x})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hπx)
  set V : Ideal S := m.comap π ⊓ Ideal.span {x} with hV
  have hVK : V ≤ K := inf_le_right.trans ((Ideal.span_singleton_le_iff_mem _).mpr hxK)
  -- a nonzero element of `V`
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm.1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hmle hz)
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  have huV : c' * x ∈ V := ⟨by change π (c' * x) ∈ m; rw [map_mul, hc]; exact hz,
    Ideal.mem_span_singleton'.mpr ⟨c', rfl⟩⟩
  have hu0 : c' * x ≠ 0 := fun h => hz0 (by rw [← hc, ← map_mul, h, map_zero])
  have hVatom : IsAtom V := by
    refine isAtom_of_forall (fun h => hu0 (by rw [h] at huV; exact (Submodule.mem_bot _).mp huV))
      fun v hv hv0 => fun w hw => ?_
    have hπv : π v ≠ 0 := fun h => hv0 (hinj v (hVK hv) h)
    have hspan := span_eq_of_isAtom hm hv.1 hπv
    have hw' : π w ∈ Ideal.span {π v} := by rw [hspan]; exact hw.1
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hw'
    obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective d
    have hdiff : w - d' * v = 0 := hinj _ (K.sub_mem (hVK hw) (K.mul_mem_left _ (hVK hv)))
      (by rw [map_sub, map_mul, hd, sub_self])
    rw [sub_eq_zero] at hdiff
    rw [hdiff]
    exact Ideal.mem_span_singleton'.mpr ⟨d', rfl⟩
  have hVsoc : V ≤ Ring.socle S :=
    TauCeti.le_socle ((isSimpleModule_iff_isAtom).mpr hVatom)
  have : c' * x ∈ Ring.socle S ⊓ K := ⟨hVsoc huV, hVK huV⟩
  rw [hdisj] at this
  exact hu0 ((Submodule.mem_bot _).mp this)

omit [IsSemisimpleRing (S ⧸ Ring.socle S)] in
/-- Utumi's socle argument, with the semi-Artinian hypothesis only at the socle. -/
theorem socle_eq_top_of_isCSRing_of_cover (hreg : IsVonNeumannRegular S)
    (hsp : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular S)
    (hcs : IsCSRing S)
    (hsa : Ring.socle S ≠ ⊤ → ∃ M : Ideal S, Ring.socle S ≤ M ∧ M ≠ Ring.socle S ∧
      ∀ M' : Ideal S, Ring.socle S ≤ M' → M' ≤ M → M' = Ring.socle S ∨ M' = M)
    (hess : ∀ K : Ideal S, K ≠ ⊥ → Ring.socle S ⊓ K ≠ ⊥) : Ring.socle S = ⊤ := by
  classical
  by_contra hne
  obtain ⟨M, hNM, hMne, hmin⟩ := hsa hne
  obtain ⟨x, hxM, hxN⟩ : ∃ x, x ∈ M ∧ x ∉ Ring.socle S := by
    by_contra hcon
    push Not at hcon
    exact hMne (le_antisymm (fun z hz => hcon z hz) hNM)
  obtain ⟨e, heidem, ⟨t, het⟩, hxe⟩ := exists_isIdempotentElem_left hreg x
  have heM : e ∈ M := by rw [het]; exact Ideal.mul_mem_left _ t hxM
  have heN : e ∉ Ring.socle S := fun hcon => hxN (by rw [← hxe]; exact Ideal.mul_mem_left _ x hcon)
  obtain ⟨h, hho, hhne, hhmem, hehh, hhhe⟩ := exists_orthogonalIdempotents_mem_socle_corner
    hreg (exists_mul_mem_socle_ne_zero hreg hsp hess) heidem heN
  set A : Ideal S := Ideal.span (Set.range fun k => h (2 * k)) with hA
  obtain ⟨f, hf, hAess⟩ := DartLean.exists_idem_isEssentialIn hcs A
  have hevenf : ∀ k, h (2 * k) * f = h (2 * k) := by
    intro k
    obtain ⟨s, hs⟩ :=
      Ideal.mem_span_singleton'.mp (hAess.le (Ideal.subset_span ⟨k, rfl⟩ : h (2 * k) ∈ A))
    rw [← hs, mul_assoc, hf.eq]
  have hfodd : ∀ k, f * h (2 * k + 1) = 0 := by
    intro k
    refine mul_eq_zero_of_isEssentialIn_span hns hAess ?_
    have hle : A ≤ LinearMap.ker (LinearMap.mulRight S (h (2 * k + 1))) := by
      rw [hA, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply]
      exact hho.ortho (by omega)
    intro a ha
    simpa using hle ha
  have hle1 : Ring.socle S ≤ Ring.socle S ⊔ Ideal.span ({f * e} : Set S) := le_sup_left
  have hle2 : Ring.socle S ⊔ Ideal.span ({f * e} : Set S) ≤ M :=
    sup_le hNM (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mul_mem_left _ f heM)
  have heven : OrthogonalIdempotents (fun k => h (2 * k)) :=
    hho.embedding ⟨fun k => 2 * k, fun a b hab => by dsimp only at hab; omega⟩
  have hodd : OrthogonalIdempotents (fun k => h (2 * k + 1)) :=
    hho.embedding ⟨fun k => 2 * k + 1, fun a b hab => by dsimp only at hab; omega⟩
  rcases hmin _ hle1 hle2 with hcase | hcase
  · have hzN : f * e ∈ Ring.socle S := by
      have hmem : f * e ∈ Ring.socle S ⊔ Ideal.span ({f * e} : Set S) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      rwa [hcase] at hmem
    refine not_forall_mul_eq_of_mem_socle' hzN heven (fun k => hhne _) fun k => ?_
    rw [show h (2 * k) * (f * e) = h (2 * k) * f * e from (mul_assoc _ _ _).symm,
      hevenf k, hhhe]
  · have hemem : e ∈ Ring.socle S ⊔ Ideal.span ({f * e} : Set S) := by rw [hcase]; exact heM
    obtain ⟨n₀, hn₀, w, hw, hsum⟩ := Submodule.mem_sup.mp hemem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    refine not_forall_mul_eq_of_mem_socle hn₀ hodd (fun k => hhne _) fun k => ?_
    have hkill : w * h (2 * k + 1) = 0 := by
      rw [← ha, smul_eq_mul, mul_assoc, mul_assoc, hehh, hfodd, mul_zero]
    change n₀ * h (2 * k + 1) = h (2 * k + 1)
    calc n₀ * h (2 * k + 1)
        = (n₀ + w) * h (2 * k + 1) - w * h (2 * k + 1) := by noncomm_ring
      _ = e * h (2 * k + 1) := by rw [hsum, hkill, sub_zero]
      _ = h (2 * k + 1) := hehh _

/-- **A von Neumann regular left CS ring whose socle quotient is semisimple is semisimple.** -/
theorem isSemisimpleRing_of_quotient_socle (hreg : IsVonNeumannRegular S) (hcs : IsCSRing S) :
    IsSemisimpleRing S := by
  have hsp : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0 := by
    intro a ha
    obtain ⟨y, hy⟩ := hreg a
    rw [hy, ha y]
  refine (socle_eq_top_iff_isSemisimpleRing S).mp (socle_eq_top_of_isCSRing_of_cover hreg hsp
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hcs exists_cover_socle
    isEssential_socle_of_quotient)

omit [IsSemisimpleRing (S ⧸ Ring.socle S)] in
/-- **An idempotent with semisimple corner lies in the socle** (regular rings). -/
theorem mem_socle_of_isSemisimpleRing_corner (hreg : IsVonNeumannRegular S) {f : S}
    (hf : IsIdempotentElem f) [IsSemisimpleRing hf.Corner] : f ∈ Ring.socle S := by
  -- the corner elements whose underlying element lies in the socle of `S`
  let P : Ideal hf.Corner :=
    { carrier := {y | y.val ∈ Ring.socle S}
      add_mem' := fun ha hb => (Ring.socle S).add_mem ha hb
      zero_mem' := (Ring.socle S).zero_mem
      smul_mem' := fun c y hy => (Ring.socle S).mul_mem_left c.val hy }
  have hsocP : Ring.socle hf.Corner ≤ P := by
    refine TauCeti.socle_le fun m hm => ?_
    have hmat : IsAtom m := (isSimpleModule_iff_isAtom).mp hm
    intro x hxm
    change x.val ∈ Ring.socle S
    by_cases hx0 : x.val = 0
    · rw [hx0]; exact (Ring.socle S).zero_mem
    have hxf : x.val * f = x.val := Corner.val_mul hf x
    have hfx : f * x.val = x.val := Corner.mul_val hf x
    -- `S x` is a minimal left ideal of `S`
    have hatom : IsAtom (Ideal.span {x.val} : Ideal S) := by
      refine isAtom_of_forall (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0) ?_
      intro z hz hz0
      rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨y, hy⟩ := hreg z
      -- `u = y z`, idempotent with `S u = S z`
      have hu0 : y * z ≠ 0 := fun h => hz0 (by rw [hy, mul_assoc, h, mul_zero])
      have hfu0 : f * (y * z) ≠ 0 := by
        intro h
        apply hu0
        calc y * z = y * (z * y * z) := by rw [← hy]
          _ = y * c * (x.val * f) * (y * z) := by rw [← hc, hxf]; noncomm_ring
          _ = 0 := by rw [mul_assoc (y * c), mul_assoc x.val, h, mul_zero, mul_zero]
      have hwmem : f * (y * z) ∈ Subsemigroup.corner f := (Subsemigroup.mem_corner_iff hf).mpr
        ⟨by rw [← mul_assoc, hf.eq], by
          rw [← hc, mul_assoc, mul_assoc, mul_assoc, hxf]⟩
      set w : hf.Corner := ⟨f * (y * z), hwmem⟩
      have hwm : w ∈ m := by
        have : w = Corner.proj hf (y * c) * x := by
          refine Subtype.ext ?_
          change f * (y * z) = f * (y * c) * f * x.val
          rw [← hc, mul_assoc (f * (y * c)) f, hfx]; noncomm_ring
        rw [this]; exact m.smul_mem _ hxm
      have hw0 : w ≠ 0 := fun h => hfu0 (congrArg Subtype.val h)
      have hxw : x ∈ Ideal.span {w} := by rw [span_eq_of_isAtom hmat hwm hw0]; exact hxm
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hxw
      have hx' : x.val = d.val * f * y * z := by
        rw [← hd]; change d.val * (f * (y * z)) = _; noncomm_ring
      rw [hx']
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self z)
    exact TauCeti.le_socle ((isSimpleModule_iff_isAtom).mpr hatom)
      (Ideal.mem_span_singleton_self _)
  have h1 : (1 : hf.Corner) ∈ Ring.socle hf.Corner := by
    rw [(socle_eq_top_iff_isSemisimpleRing hf.Corner).mpr inferInstance]; trivial
  exact hsocP h1

end CSRegSocle

end DartLean
