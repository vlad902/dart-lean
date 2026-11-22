module

public import DartLean.Slop.Rings.R_189.HereditaryStep

@[expose] public section

namespace DartLean

/-! # Every left `R_Y`-ideal of `RING_000189` decomposes

`R_189.decomp_all : ∀ Y, Decomp Y`: for every `Y ⊆ ℝ`, every left ideal of
`R_Y = ℚ + C(E_{F(Y)})` is an independent sum of principal left ideals with idempotent
generators. The proof is a strong induction on `#Y`:

* `#Y ≤ ℵ₀`: `R_Y` is countable, so a left ideal is countable, and Kaplansky's argument
  (`R_189.exists_orth_decomp`) splits it into orthogonal idempotents.
* `#Y = κ > ℵ₀`: enumerate `Y` by `κ.ord.ToType`. For a lower set `I` let
  `W I = cl(I) ∩ Y`, a closed set for `L` (`Closure.lean`) with `#W I < κ` when `I ≠ univ`.
  Zorn's lemma on pairs `(I, E)` with `E` decomposing `L ∩ R_{W I}` gives a maximal pair, and the
  step lemma (`Good.extend`, using the induction hypothesis on `W (Iic i)`) shows `I = univ`.

This is the Eklof-filtration replacement for Bergman's coproduct theorem in Ara–Goodearl,
*Leavitt path algebras of separated graphs*, J. reine angew. Math. 669 (2012), Thm 3.7.
-/

namespace R_189

open CohnPath R_189 Cardinal

/-- **The countable case.** -/
theorem decomp_of_countable {Y : Set ℝ} (hY : Y.Countable) : Decomp Y := by
  intro J hJ
  obtain ⟨E, hEJ, hidem, horth, hspan⟩ := R_189.exists_orth_decomp (RY_reg Y) hJ
    ((countable_fix hY).mono fun x hx => hJ.sub x hx)
  refine ⟨E, hEJ, hidem, indepL_of_orth hidem horth, fun a ha => ?_⟩
  obtain ⟨g, hg, hag⟩ := hspan a ha
  rw [← hag]
  clear hag
  have haY : a ∈ RY Y := hJ.sub a ha
  induction hg using AddSubgroup.closure_induction with
  | mem e he => exact mem_indSpan_of haY he
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | neg x _ hx => rw [mul_neg]; exact Submodule.neg_mem _ hx

/-- A decomposition of `L ∩ R_W` from `Decomp W`. -/
theorem good_of_decomp {Y W : Set ℝ} {L : Submodule ℚ R_189} (hL : LId Y L) (hW : W ⊆ Y)
    (hdec : Decomp W) : ∃ E, Good L W E := by
  obtain ⟨E, hEJ, hidem, hind, hspan⟩ := hdec (cut L W) (LId_cut hL hW)
  exact ⟨E, fun e he => hEJ he, hidem, hind, fun x hx hxW => hspan ⟨hx, hxW⟩⟩

theorem isClosedFor_inter {L : Submodule ℚ R_189} {Y W : Set ℝ} (hL : LId Y L)
    (hW : IsClosedFor L.toAddSubgroup W) : IsClosedFor L.toAddSubgroup (W ∩ Y) := by
  intro x hx
  rw [← pi_pi, show pi Y x = x from hL.sub x hx]
  exact hW x hx

section Zorn

variable {ι : Type} [LinearOrder ι] {J : Submodule ℚ R_189} {W : Set ι → Set ℝ}

/-- Chains of decompositions have upper bounds. -/
theorem chain_bound (hWmono : ∀ {I I' : Set ι}, I ⊆ I' → W I ⊆ W I')
    (hWsUnion : ∀ 𝒮 : Set (Set ι), DirectedOn (· ⊆ ·) 𝒮 → 𝒮.Nonempty →
      W (⋃₀ 𝒮) = ⋃ I ∈ 𝒮, W I) :
    ∀ c ⊆ {p : Set ι × Set R_189 | IsLowerSet p.1 ∧ Good J (W p.1) p.2},
      IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ {p : Set ι × Set R_189 | IsLowerSet p.1 ∧
        Good J (W p.1) p.2}, ∀ z ∈ c, z ≤ ub := by
  intro c hcPset hchain y hy
  have hne : c.Nonempty := ⟨y, hy⟩
  let ub : Set ι × Set R_189 := (⋃₀ (Prod.fst '' c), ⋃₀ (Prod.snd '' c))
  have hdir1 : DirectedOn (fun p q => W p.1 ⊆ W q.1) c := by
    intro p hp q hq
    rcases hchain.total hp hq with h | h
    · exact ⟨q, hq, hWmono h.1, le_rfl⟩
    · exact ⟨p, hp, le_rfl, hWmono h.1⟩
  have hWub : W ub.1 = ⋃ p ∈ c, W p.1 := by
    have hdirS : DirectedOn (· ⊆ ·) (Prod.fst '' c) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rcases hchain.total hp hq with h | h
      · exact ⟨_, ⟨q, hq, rfl⟩, h.1, le_rfl⟩
      · exact ⟨_, ⟨p, hp, rfl⟩, le_rfl, h.1⟩
    rw [hWsUnion _ hdirS (hne.image _), Set.biUnion_image]
  have hsub : ∀ p ∈ c, W p.1 ⊆ W ub.1 := fun p hp => by
    rw [hWub]; exact Set.subset_biUnion_of_mem (u := fun p => W p.1) hp
  refine ⟨ub, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isLowerSet_sUnion fun s ⟨p, hp, hps⟩ => hps ▸ (hcPset hp).1
  · rintro x ⟨_, ⟨p, hp, rfl⟩, hx⟩
    obtain ⟨hxJ, hxW⟩ := (hcPset hp).2.1 x hx
    exact ⟨hxJ, RY_mono (hsub p hp) (show x ∈ RY (W p.1) from hxW)⟩
  · rintro x ⟨_, ⟨p, hp, rfl⟩, hx⟩
    exact (hcPset hp).2.2.1 x hx
  · refine IndepL.sUnion (fun E ⟨p, hp, hpE⟩ => hpE ▸ (hcPset hp).2.2.2.1) ?_ (hne.image _)
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rcases hchain.total hp hq with h | h
    · exact ⟨_, ⟨q, hq, rfl⟩, h.2, le_rfl⟩
    · exact ⟨_, ⟨p, hp, rfl⟩, le_rfl, h.2⟩
  · intro x hxJ hxW
    classical
    obtain ⟨T, hT⟩ := exists_finite_pi_eq x
    let F : Finset ℝ := T.filter (· ∈ W ub.1)
    have hF : (↑F : Set ℝ) = W ub.1 ∩ ↑T := by
      ext a; simp [F, and_comm]
    have hFsub : (↑F : Set ℝ) ⊆ ⋃ p ∈ c, W p.1 := by
      rw [hF, ← hWub]; exact Set.inter_subset_left
    obtain ⟨p, hp, hFp⟩ := hdir1.exists_mem_subset_of_finset_subset_biUnion hne hFsub
    have hxF : pi (↑F) x = x := by rw [hF, ← pi_eq_pi_inter hT, hxW]
    have hxp : pi (W p.1) x = x := by
      rw [← hxF, pi_pi, Set.inter_eq_right.2 hFp]
    have hEp : p.2 ⊆ ub.2 := Set.subset_sUnion_of_mem (Set.mem_image_of_mem Prod.snd hp)
    exact indSpan_mono (RY_le (hsub p hp)) hEp ((hcPset hp).2.2.2.2 x hxJ hxp)
  · intro z hz
    exact ⟨Set.subset_sUnion_of_mem ⟨z, hz, rfl⟩, Set.subset_sUnion_of_mem ⟨z, hz, rfl⟩⟩

/-- **The Zorn argument.** -/
theorem exists_good_univ (hWmono : ∀ {I I' : Set ι}, I ⊆ I' → W I ⊆ W I')
    (hWsUnion : ∀ 𝒮 : Set (Set ι), DirectedOn (· ⊆ ·) 𝒮 → 𝒮.Nonempty →
      W (⋃₀ 𝒮) = ⋃ I ∈ 𝒮, W I)
    (hbase : ∃ E, Good J (W ∅) E)
    (hext : ∀ I : Set ι, IsLowerSet I → ∀ i, I ⊆ Set.Iic i → ∀ E, Good J (W I) E →
      ∃ E', E ⊆ E' ∧ Good J (W (Set.Iic i)) E') :
    ∃ E, Good J (W Set.univ) E := by
  obtain ⟨E₀, hE₀⟩ := hbase
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ _ (chain_bound hWmono hWsUnion) (∅, E₀)
    ⟨isLowerSet_empty, hE₀⟩
  obtain ⟨hmlow, hmgood⟩ := hm.prop
  have hmuniv : m.1 = Set.univ := by
    by_contra hne
    obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
    have hIio : m.1 ⊆ Set.Iic i := by
      intro j hj
      by_contra hij
      exact hi (hmlow (le_of_lt (lt_of_not_ge hij)) hj)
    obtain ⟨E', hEE', hgood⟩ := hext m.1 hmlow i hIio m.2 hmgood
    have := hm.2 ⟨IsLowerSet.Iic i, hgood⟩ (show m ≤ (Set.Iic i, E') from ⟨hIio, hEE'⟩)
    exact hi (this.1 (Set.mem_Iic.2 le_rfl))
  exact ⟨m.2, hmuniv ▸ hmgood⟩

end Zorn

/-- **Every `R_Y` decomposes.** -/
theorem decomp_all (Y : Set ℝ) : Decomp Y := by
  suffices h : ∀ κ : Cardinal.{0}, ∀ Y : Set ℝ, #Y = κ → Decomp Y from h _ Y rfl
  intro κ
  induction κ using WellFoundedLT.induction with
  | _ κ ih =>
  intro Y hY J hJ
  by_cases hc : κ ≤ ℵ₀
  · exact decomp_of_countable (Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 (hY ▸ hc))) J hJ
  rw [not_le] at hc
  have IH : ∀ Y' : Set ℝ, #Y' < κ → Decomp Y' := fun Y' h => ih _ h Y' rfl
  obtain ⟨C⟩ := nonempty_closureData (L := J.toAddSubgroup) hJ
  obtain ⟨e⟩ : Nonempty (κ.ord.ToType ≃ Y) := Cardinal.eq.1 (by rw [mk_ord_toType, hY])
  let f : κ.ord.ToType → ℝ := fun i => (e i : ℝ)
  let W : Set κ.ord.ToType → Set ℝ := fun I => C.cl (f '' I) ∩ Y
  have hWY : ∀ I, W I ⊆ Y := fun I => Set.inter_subset_right
  have hWcl : ∀ I, IsClosedFor J.toAddSubgroup (W I) := fun I =>
    isClosedFor_inter hJ (C.isClosedFor_cl _)
  have hWmono : ∀ {I I'}, I ⊆ I' → W I ⊆ W I' := fun h =>
    Set.inter_subset_inter_left _ (C.cl_mono (Set.image_mono h))
  have hWsize : ∀ I, #(W I) ≤ max ℵ₀ #I := fun I =>
    (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans ((C.mk_cl_le _).trans
      (max_le_max le_rfl Cardinal.mk_image_le))
  have hWuniv : W Set.univ = Y := by
    refine Set.Subset.antisymm Set.inter_subset_right fun y hy => ⟨C.subset_cl _ ?_, hy⟩
    exact ⟨e.symm ⟨y, hy⟩, trivial, by simp [f]⟩
  have hsmall : ∀ i : κ.ord.ToType, #(W (Set.Iic i)) < κ := by
    intro i
    have h1 : #(Set.Iio i) < κ := by
      have := Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
      rwa [mk_ord_toType] at this
    have h2 : #(Set.Iic i) < κ := by
      rw [← Set.insert_Iio]
      exact Cardinal.mk_insert_le.trans_lt
        (Cardinal.add_lt_of_lt hc.le h1 (Cardinal.one_lt_aleph0.trans hc))
    exact (hWsize _).trans_lt (max_lt hc h2)
  obtain ⟨E, hE⟩ : ∃ E, Good J (W Set.univ) E := by
    refine exists_good_univ (J := J) hWmono ?_ ?_ ?_
    · intro 𝒮 hdir hne
      have himg : f '' ⋃₀ 𝒮 = ⋃₀ ((fun I => f '' I) '' 𝒮) := by
        rw [Set.image_sUnion, Set.sUnion_image]
      have hdirS : DirectedOn (· ⊆ ·) ((fun I => f '' I) '' 𝒮) := by
        rintro _ ⟨I, hI, rfl⟩ _ ⟨I', hI', rfl⟩
        obtain ⟨K, hK, h1, h2⟩ := hdir I hI I' hI'
        exact ⟨_, ⟨K, hK, rfl⟩, Set.image_mono h1, Set.image_mono h2⟩
      simp only [W]
      rw [himg, C.cl_sUnion hdirS (hne.image _), Set.biUnion_image, Set.iUnion₂_inter]
    · exact good_of_decomp hJ (hWY ∅) (IH _ ((hWsize ∅).trans_lt (by simpa using hc)))
    · intro I _ i hI E hE
      exact hE.extend hJ (hWmono hI) (hWY _) (hWcl I) (IH _ (hsmall i))
  rw [hWuniv] at hE
  exact ⟨E, fun x hx => (hE.1 x hx).1, hE.2.1, hE.2.2.1, fun x hx => hE.2.2.2 x hx (hJ.sub x hx)⟩

end R_189

end DartLean
