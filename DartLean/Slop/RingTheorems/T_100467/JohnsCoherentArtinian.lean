module

public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.ChainConditions.BjorkFGChain
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Right Johns + left coherent ⟹ right Artinian

J. Chen, N. Ding and M. F. Yousif, *On Noetherian rings with essential socle*, J. Aust. Math. Soc.
76 (2004) 39–49, Theorem 2.13, proved without Vámos' lemma or flat-module factorizations.  We work
left-handedly, in a **left Johns** ring `S` (left Noetherian, `l(r(L)) = L` for every left ideal)
in which right annihilators of finite sets are finitely generated right ideals (right coherence,
in elementwise form):

* `exists_smul_ne_zero_jacobson_smul_eq_zero` — for a nilpotent `J` and `v ≠ 0` in any module,
  some `u v ≠ 0` is killed by `J`;
* `isArtinianRing_of_isLeftDualRing` — given a descending chain `L₀ ⊇ L₁ ⊇ ⋯` with intersection
  `L = Σ S fᵢ`, coherence gives `r(L) = Σ gⱼ S` (finite), so `L = l(r(L)) = l(g₁, …, gₘ)` is the
  kernel of `φ : S → Sᵐ, x ↦ (x gⱼ)`.  The images `φ(Lₖ)` meet `Soc(S)ᵐ` in a descending chain
  of submodules of a finite-length module, which stabilizes at some `n`; since `Soc(S) = r(J)` and
  `J` is nilpotent, any `x ∈ Lₙ ∖ L` has a multiple `u x ∉ L` with `φ(u x) ∈ Soc(S)ᵐ`, and then
  `u x ∈ Lₖ` for all `k`, a contradiction.  So `Lₙ = L`.
-/

namespace JohnsCoherent

/-- **Essential `J`-socle of any module** when `J` is nilpotent: every nonzero `v` has a multiple
`u • v ≠ 0` killed by `J`. -/
theorem exists_smul_ne_zero_jacobson_smul_eq_zero {S : Type*} {M : Type*} [Ring S]
    [AddCommGroup M] [Module S M] (hJ : IsNilpotent (Ring.jacobson S)) {v : M} (hv : v ≠ 0) :
    ∃ u : S, u • v ≠ 0 ∧ ∀ j ∈ Ring.jacobson S, j • u • v = 0 := by
  classical
  obtain ⟨n, hn⟩ := hJ
  have hex : ∃ k, ∀ a ∈ Ring.jacobson S ^ k, a • v = 0 :=
    ⟨n, fun a ha => by
      rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at ha
      rw [ha, zero_smul]⟩
  have h0 : Nat.find hex ≠ 0 := fun h => hv (by
    have := Nat.find_spec hex 1 (by rw [h, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    rwa [one_smul] at this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hnot := Nat.find_min hex (show k < Nat.find hex by omega)
  push Not at hnot
  obtain ⟨a, ha, hav⟩ := hnot
  refine ⟨a, hav, fun j hj => ?_⟩
  rw [smul_smul]
  apply Nat.find_spec hex
  rw [hk, Nat.succ_eq_add_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [zero_add, Submodule.pow_one]
    exact Ideal.mul_mem_right _ _ hj
  · rw [Submodule.pow_succ' _ hk0.ne']
    exact Submodule.mul_mem_mul hj ha

variable {S : Type u} [Ring S]

/-- **Left Johns + right coherent (elementwise) ⟹ left Artinian.** -/
theorem isArtinianRing_of_isLeftDualRing [IsNoetherianRing S] (hd : IsLeftDualRing S)
    (hcoh : ∀ F : Finset S, ∃ G : Finset S, (∀ g ∈ G, ∀ f ∈ F, f * g = 0) ∧
      ∀ x : S, (∀ g ∈ G, x * g = 0) → ∀ y : S, (∀ f ∈ F, f * y = 0) → x * y = 0) :
    IsArtinianRing S := by
  classical
  have hJ := isNilpotent_jacobson_of_johns hd
  have hsoc := socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd
  have hNs : IsNoetherian S (Ring.socle S) := inferInstance
  have : IsArtinian S (Ring.socle S) :=
    ((IsSemisimpleModule.finite_tfae (R := S) (M := Ring.socle S)).out 2 3).mp hNs
  refine monotone_stabilizes_iff_artinian.mp fun f => ?_
  set g : ℕ → Ideal S := fun k => OrderDual.ofDual (f k) with hgdef
  have hg : Antitone g := fun a b h => f.monotone h
  set L : Ideal S := ⨅ k, g k with hLdef
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian L
  obtain ⟨G, hGF, hG⟩ := hcoh F
  have hFL : ∀ a ∈ F, a ∈ L := fun a ha => hF ▸ Submodule.subset_span ha
  have hL : ∀ x, x ∈ L ↔ ∀ b ∈ G, x * b = 0 := by
    intro x
    constructor
    · intro hx b hb
      have hle : L ≤ LinearMap.ker (LinearMap.toSpanSingleton S S b) := by
        rw [← hF, Submodule.span_le]
        intro a ha
        simp [hGF b hb a ha]
      simpa using hle hx
    · intro hx
      exact hd.mem_of_forall L fun y hy => hG x hx y fun a ha => hy a (hFL a ha)
  let φ : S →ₗ[S] (G → S) := LinearMap.pi fun b => LinearMap.toSpanSingleton S S b.val
  have hφ : ∀ x b, φ x b = x * b.val := fun x b => by simp [φ]
  let ι : (G → Ring.socle S) →ₗ[S] (G → S) :=
    LinearMap.pi fun b => (Ring.socle S).subtype.comp (LinearMap.proj b)
  let W : ℕ →o (Submodule S (G → Ring.socle S))ᵒᵈ :=
    ⟨fun k => OrderDual.toDual ((Submodule.map φ (g k)).comap ι),
      fun a b h => Submodule.comap_mono (Submodule.map_mono (hg h))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes W
  have key : g n ≤ L := by
    intro x hx
    by_contra hxL
    rw [hL] at hxL
    push Not at hxL
    obtain ⟨b0, hb0, hx0⟩ := hxL
    have hv : φ x ≠ 0 := fun h => hx0 (by
      have := congrFun h ⟨b0, hb0⟩
      rwa [hφ] at this)
    obtain ⟨u, hu, huJ⟩ := exists_smul_ne_zero_jacobson_smul_eq_zero hJ hv
    have hφu : φ (u * x) = u • φ x := by rw [← smul_eq_mul, map_smul]
    have hcomp : ∀ i, φ (u * x) i ∈ Ring.socle S := fun i => by
      rw [hsoc, mem_rightAnnihilatorIdeal]
      intro j hj
      have := congrFun (huJ j hj) i
      simpa [hφu] using this
    let a : G → Ring.socle S := fun i => ⟨φ (u * x) i, hcomp i⟩
    have hιa : ι a = φ (u * x) := by ext i; simp [ι, a]
    have hmem : ∀ k, u * x ∈ g k := by
      intro k
      rcases le_total k n with hkn | hnk
      · exact hg hkn ((g n).smul_mem u hx)
      · have ha : a ∈ OrderDual.ofDual (W n) :=
          ⟨u * x, (g n).smul_mem u hx, hιa.symm⟩
        rw [hn k hnk] at ha
        obtain ⟨z, hz, hzeq⟩ := ha
        have hsub : u * x - z ∈ L := (hL _).2 fun b hb => by
          have := congrFun (hzeq.trans hιa) ⟨b, hb⟩
          rw [hφ, hφ] at this
          rw [sub_mul, this, sub_self]
        have := (g k).add_mem ((Submodule.mem_iInf g).mp hsub k) hz
        rwa [sub_add_cancel] at this
    have hxL' : u * x ∈ L := (Submodule.mem_iInf g).mpr hmem
    refine hu ?_
    rw [← hφu]
    funext i
    rw [hφ]
    exact (hL _).1 hxL' i.val i.property
  refine ⟨n, fun m hm => ?_⟩
  change g n = g m
  exact le_antisymm (key.trans (iInf_le g m)) (hg hm)

variable {R : Type u} [Ring R]

/-- **Chen–Ding–Yousif, Theorem 2.13**: a right Johns (right Noetherian, right dual), left
coherent ring is right Artinian. -/
theorem isArtinianRing_op (hN : P_64.right R) (hd : P_91.right R) (hcoh : P_87.left R) :
    IsArtinianRing Rᵐᵒᵖ := by
  have : IsNoetherianRing Rᵐᵒᵖ := hN
  refine isArtinianRing_of_isLeftDualRing (isLeftDualRing_iff.mp hd) fun F => ?_
  classical
  obtain ⟨H, hH⟩ := Bjork.fg_leftAnnihilator_finset hcoh (F.image unop)
  refine ⟨H.image op, ?_, ?_⟩
  · intro g hg f hf
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    have hmem : h ∈ leftAnnihilator ((F.image unop : Finset R) : Set R) :=
      hH ▸ Submodule.subset_span hh
    have := (mem_leftAnnihilator.mp hmem) (unop f) (by simpa using Finset.mem_image_of_mem unop hf)
    rw [← op_unop f, ← op_mul, this, op_zero]
  · intro x hx y hy
    have hHx : ∀ h ∈ H, h * unop x = 0 := fun h hh => by
      have := hx (op h) (Finset.mem_image_of_mem op hh)
      rw [← op_unop x, ← op_mul] at this
      exact op_injective (this.trans op_zero.symm)
    have hy' : unop y ∈ leftAnnihilator ((F.image unop : Finset R) : Set R) := by
      rw [mem_leftAnnihilator]
      intro a ha
      have hfa : op a ∈ F := by simpa using ha
      have := hy (op a) hfa
      rw [← op_unop y, ← op_mul] at this
      exact op_injective (by simpa using this)
    rw [← hH] at hy'
    have hle : Submodule.span R (H : Set R) ≤ LinearMap.ker (LinearMap.toSpanSingleton R R (unop x)) := by
      rw [Submodule.span_le]
      intro h hh
      simp [hHx h hh]
    have := hle hy'
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at this
    rw [← op_unop x, ← op_unop y, ← op_mul, this, op_zero]

end JohnsCoherent

end DartLean
