module

public import DartLean.Slop.Distributive.UniserialNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100133` — a uniserial ring Noetherian on one side is Noetherian on both

**Citation** (`T_100133/CITE.yaml`): G. Puninski, *Serial Rings*, Kluwer (2001), Lemma 7.16,
p. 85: *"Let R be a uni-serial, right Noetherian ring. Then R is left Noetherian, moreover either
R is a domain or R is Artinian."*  (Uni-serial ring = `R_R` and `_R R` uniserial, p. 1.)

**Generalization.**  The entry's row is right Noetherian ⟹ left Noetherian (`symmetric: false`,
so DaRT adds the mirror).  The theorem takes the side-4 hypothesis `P_64.left R ∨ P_64.right R`
and concludes both sides, i.e. the row together with its mirror.

**Proof** (`DartLean/Slop/Distributive/UniserialNoetherian.lean`, elementwise, without Puninski's quiver
Lemma 7.12): a non-unit `p` with `R p = pR` = non-units, every nonzero element is `u pᵏ = pᵏ v`
with `u, v` units, so every one-sided ideal is `0` or a power of `p`. -/

variable {R : Type u} [Ring R]

/-- **T_100133** (Puninski, *Serial Rings*, Lemma 7.16): a ring whose left and right ideals are
chains and which is Noetherian on one side is left and right Noetherian.  Generalized from
"right Noetherian ⟹ left Noetherian" to the side-4 form (the row plus its mirror). -/
@[dart_ring_theorem]
theorem T_100133 :
    P_76.left R ∧ P_76.right R ∧ (P_64.left R ∨ P_64.right R) → P_64.left R ∧ P_64.right R :=
  fun ⟨h76l, h76r, h64⟩ => by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨inferInstanceAs (IsNoetherianRing R), inferInstanceAs (IsNoetherianRing Rᵐᵒᵖ)⟩
  obtain ⟨p, hp⟩ := UniserialNoeth.exists_gen_of_or h76l h76r h64
  exact ⟨hp.isNoetherianRing, hp.toOp.isNoetherianRing⟩

end DartLean
