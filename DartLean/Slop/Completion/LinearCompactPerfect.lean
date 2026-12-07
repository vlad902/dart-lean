module

public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.ChainConditions.JonahACCP
public import DartLean.Slop.QuasiFrobenius.NakayamaKasch

@[expose] public section

/-!
# Linearly compact rings with T-nilpotent radical are Artinian

Lam, *Exercises in Modules and Rings* (2007), Ex. 19.28–19.30 (Osofsky–Sandomierski): if `R_R`
is linearly compact and `R` is left or right perfect then `R` is right Artinian.  Everything here
is left-handed, and only the T-nilpotence half of perfectness is used (`R ⧸ J(R)` is semisimple
for any linearly compact ring, `isSemisimpleRing_quotient_jacobson`).

* `IsLinearlyCompact.isArtinian_of_isSemisimpleModule` — a linearly compact semisimple module is
  a *finite* direct sum of simples, hence of finite length.
* `IsLinearlyCompact.isNoetherian_of_isLeftTNilpotent` — Lam Ex. 19.29: over a ring with `R ⧸ J`
  semisimple and `J` left T-nilpotent, a linearly compact module is Noetherian (each submodule
  `P` has `P ⧸ J P` finitely generated semisimple, and `J P` is superfluous).
* `IsLinearlyCompact.isArtinian_of_isRightTNilpotent` — Lam Ex. 19.28: if instead `J` is right
  T-nilpotent, every nonzero module has a simple submodule; the socle of each quotient is then of
  finite length and essential, which forces descending chains to stop.
-/

universe u v

namespace DartLean

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- A **linearly compact semisimple module is Artinian** (indeed of finite length): if
`M = ⨁_{S ∈ s} S` with `s` infinite, the system `x ≡ c_S (mod ⨁_{T ≠ S} T)` (with `0 ≠ c_S ∈ S`)
is finitely solvable but would need a solution with infinitely many nonzero components. -/
theorem IsLinearlyCompact.isArtinian_of_isSemisimpleModule (h : IsLinearlyCompact R M)
    [IsSemisimpleModule R M] : IsArtinian R M := by
  classical
  obtain ⟨s, hind, htop, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R M
  have hfin : s.Finite := by
    by_contra hinf
    have hne : ∀ S : s, ∃ c ∈ (S : Submodule R M), c ≠ 0 := fun S => by
      have := hsimple S S.property
      have : Nontrivial S := IsSimpleModule.nontrivial R S
      obtain ⟨⟨c, hc⟩, hc0⟩ := exists_ne (0 : (S : Submodule R M))
      exact ⟨c, hc, fun h => hc0 (Subtype.ext h)⟩
    choose c hcS hc0 using hne
    have hcle : ∀ S T : s, T ≠ S → c T ∈ sSup (s \ {(S : Submodule R M)}) := fun S T hTS =>
      le_sSup (Set.mem_sdiff_of_mem T.property fun h => hTS (Subtype.ext h)) (hcS T)
    obtain ⟨x, hx⟩ := h.system (fun S : s => sSup (s \ {(S : Submodule R M)})) c
      fun F => ⟨∑ T ∈ F, c T, fun S hS => by
        rw [← Finset.add_sum_erase F c hS, add_sub_cancel_left]
        exact Submodule.sum_mem _ fun T hT => hcle S T (Finset.ne_of_mem_erase hT)⟩
    have hxtop : x ∈ ⨆ S : s, (S : Submodule R M) := by
      rw [← sSup_eq_iSup', htop]; trivial
    obtain ⟨t, ht⟩ := Submodule.exists_finset_of_mem_iSup _ hxtop
    obtain ⟨S, hSt⟩ : ∃ S : s, S ∉ t := by
      by_contra hall
      push Not at hall
      exact hinf ((t.finite_toSet.image Subtype.val).subset fun S hS => ⟨⟨S, hS⟩, hall _, rfl⟩)
    have hxS : x ∈ sSup (s \ {(S : Submodule R M)}) := by
      refine (iSup₂_le fun T hT => ?_ : ⨆ T ∈ t, (T : Submodule R M) ≤ _) ht
      exact le_sSup (Set.mem_sdiff_of_mem T.property fun h => hSt (Subtype.ext h ▸ hT))
    have hcS' : c S ∈ sSup (s \ {(S : Submodule R M)}) := by
      have := sub_mem hxS (hx S)
      rwa [sub_sub_cancel] at this
    have hbot := (hind S.property).le_bot ⟨hcS S, hcS'⟩
    exact hc0 S hbot
  have key : (∃ s : Set (Submodule R M), s.Finite ∧ sSupIndep s ∧ sSup s = ⊤ ∧
      ∀ m ∈ s, IsSimpleModule R m) ↔ IsArtinian R M :=
    (IsSemisimpleModule.finite_tfae (R := R) (M := M)).out 5 3
  exact key.mp ⟨s, hfin, hind, htop, hsimple⟩

/-- **Lam, *Exercises in Modules and Rings*, Ex. 19.29**: if `R ⧸ J(R)` is semisimple and `J(R)`
is left T-nilpotent, every linearly compact left module is Noetherian. -/
theorem IsLinearlyCompact.isNoetherian_of_isLeftTNilpotent (h : IsLinearlyCompact R M)
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R)) (hT : IsLeftTNilpotent (Ring.jacobson R)) :
    IsNoetherian R M := by
  classical
  refine ⟨fun P => ?_⟩
  have hP : IsLinearlyCompact R P := h.of_le P
  set K : Submodule R P := Ring.jacobson R • ⊤ with hK
  have : IsSemisimpleModule R (P ⧸ K) := isSemisimpleModule_quotient_jacobson_smul_top hss P
  have hq : IsLinearlyCompact R (P ⧸ K) := hP.of_surjective K.mkQ K.mkQ_surjective
  have : IsArtinian R (P ⧸ K) := hq.isArtinian_of_isSemisimpleModule
  have : Module.Finite R (P ⧸ K) :=
    ((IsSemisimpleModule.finite_tfae (R := R) (M := P ⧸ K)).out 3 1).mp this
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := P ⧸ K)
  set g := Function.surjInv K.mkQ_surjective with hg
  set L : Submodule R P := Submodule.span R (g '' S) with hL
  have hmap : L.map K.mkQ = ⊤ := by
    rw [hL, Submodule.map_span, Set.image_image]
    convert hS
    ext y
    simp [hg, Function.surjInv_eq]
  have hsup : K ⊔ L = ⊤ := by
    have := congrArg (Submodule.comap K.mkQ) hmap
    rwa [Submodule.comap_map_mkQ, Submodule.comap_top] at this
  have heq : (⊤ : Submodule R P) = L :=
    eq_of_le_sup_smul hT le_top (by rw [sup_comm, ← hK, hsup])
  rw [← Submodule.fg_top, heq]
  exact ⟨S.image g, by simp [hL]⟩

/-- **Lam, *Exercises in Modules and Rings*, Ex. 19.28 (essentially)**: if `R ⧸ J(R)` is semisimple
and `J(R)` is right T-nilpotent, every linearly compact left module is Artinian.

Every nonzero module has a simple submodule (`exists_isSimpleModule_le_of_isRightTNilpotent`).  For
a descending chain `Pₙ` with intersection `N`, the socle of `M ⧸ N` is linearly compact and
semisimple, hence Artinian, so the traces `Pₙ / N ∩ soc` stabilise — at `0`, since the `Pₙ / N`
meet in `0` — and essentiality of the socle forces `Pₙ = N` from then on. -/
theorem IsLinearlyCompact.isArtinian_of_isRightTNilpotent (h : IsLinearlyCompact R M)
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (hT : NakayamaKasch.IsRightTNilpotent (Ring.jacobson R)) : IsArtinian R M := by
  classical
  refine monotone_stabilizes_iff_artinian.mp fun f => ?_
  set g : ℕ → Submodule R M := fun n => OrderDual.ofDual (f n) with hg
  have hanti : Antitone g := fun a b hab => f.monotone hab
  set N : Submodule R M := ⨅ n, g n with hN
  have hNg : ∀ n, N ≤ g n := fun n => iInf_le _ n
  set Soc : Submodule R (M ⧸ N) := ⨆ S ∈ {S : Submodule R (M ⧸ N) | IsSimpleModule R S}, S
    with hSoc
  have : IsSemisimpleModule R Soc :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (p := id) fun S hS => by
      have : IsSimpleModule R S := hS
      exact (inferInstance : IsSemisimpleModule R S)
  have hlc : IsLinearlyCompact R Soc := (h.of_surjective N.mkQ N.mkQ_surjective).of_le Soc
  have : IsArtinian R Soc := hlc.isArtinian_of_isSemisimpleModule
  set c : ℕ → Submodule R Soc := fun n => ((g n).map N.mkQ).comap Soc.subtype with hc
  obtain ⟨n₀, hn₀⟩ := IsArtinian.monotone_stabilizes
    (⟨fun n => OrderDual.toDual (c n), fun a b hab =>
      Submodule.comap_mono (Submodule.map_mono (hanti hab))⟩ : ℕ →o (Submodule R Soc)ᵒᵈ)
  -- the stable trace is zero
  have hinf : (g n₀).map N.mkQ ⊓ Soc = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hx, hxS⟩ => ?_
    have hall : ∀ n, x ∈ (g n).map N.mkQ := by
      intro n
      rcases le_total n n₀ with hle | hle
      · exact Submodule.map_mono (hanti hle) hx
      · have h1 : (⟨x, hxS⟩ : Soc) ∈ c n₀ := hx
        have h2 : c n₀ = c n := congrArg OrderDual.ofDual (hn₀ n hle)
        rw [h2] at h1
        exact h1
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    have hy : y ∈ N := by
      refine Submodule.mem_iInf _ |>.mpr fun n => ?_
      have := hall n
      rw [← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_eq_right.mpr (hNg n)] at this
      exact this
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero N).mpr hy
  -- essentiality of the socle
  have hzero : (g n₀).map N.mkQ = ⊥ := by
    by_contra hne
    obtain ⟨S, hSle, hS0, hSs⟩ := NakayamaKasch.exists_isSimpleModule_le_of_isRightTNilpotent hT hne
    have hSSoc : S ≤ Soc := le_biSup id hSs
    exact hS0 (eq_bot_iff.mpr (hinf ▸ le_inf hSle hSSoc))
  have hgN : g n₀ ≤ N := by
    rw [← Submodule.ker_mkQ N]
    exact LinearMap.le_ker_iff_map.mpr hzero
  refine ⟨n₀, fun m hm => ?_⟩
  change OrderDual.toDual (g n₀) = OrderDual.toDual (g m)
  congr 1
  exact le_antisymm (hgN.trans (hNg m)) (hanti hm)

/-- Right T-nilpotence of `J(R)` from left T-nilpotence of `J(Rᵐᵒᵖ)` (the form `P_82.right`
supplies). -/
theorem isRightTNilpotent_of_isLeftTNilpotent_op
    (h : IsLeftTNilpotent (Ring.jacobson Rᵐᵒᵖ)) :
    NakayamaKasch.IsRightTNilpotent (Ring.jacobson R) := by
  intro a ha
  have hgJ : ∀ i, MulOpposite.op (a i) ∈ Ring.jacobson Rᵐᵒᵖ := fun i =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (ha i)
  obtain ⟨n, hn⟩ := (isLeftTNilpotent_iff_old.mp h) (fun i => MulOpposite.op (a i)) hgJ
  refine ⟨n, ?_⟩
  have key : ∀ m : ℕ, MulOpposite.op (NakayamaKasch.revProd a m) =
      NakayamaKasch.fwdProd (fun i => MulOpposite.op (a i)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        change MulOpposite.op (a (m + 1) * NakayamaKasch.revProd a m) = _
        rw [MulOpposite.op_mul, ih]
        rfl
  have := key n
  rw [NakayamaKasch.fwdProd_eq_prod, hn] at this
  exact MulOpposite.op_injective this

end DartLean
