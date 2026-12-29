module

public import GSH.Beacon.Packing
public import GSH.Mixed.Core.Selection

@[expose] public section

/-!
Select the sender before the physical attempts. Exclude from
the reverse band every possible admissible short-range witness
with at most twenty omissions, even witnesses that would never
be tested. This leaves an order of choices that is uniform in
the subsequent arithmetic family.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Opportunity Recall Counter
variable {I : Type} {U : Line} {δ g k n h b q : Nat} {T : Tables p} {C : Catalog p}
  {P : Path U}

structure Prepared (C : Catalog p) (T : Tables p) (P : Path U) (B : Control.Book I)
    (δ k H i q : Nat) : Prop where
  before : i<q
  band : P.InBand δ H i q
  safe : ¬B.Lost i
  clear : ¬C.lost T P δ k i

variable {B : Control.Book I} {H α i : Nat}

theorem sender (C : Catalog p) (T : Tables p) (metric : U.Measured δ g)
    (live : q≤P.last) (room : P.cost δ 0+110*(H*δ)≤P.cost δ q)
    (timing : width k≤B.limit.K) (long : 100*B.limit.K≤10*H)
    (linked : ∀ a n, a+n≤q →
      (∀ i, a≤i → i<a+n → P.InBand δ H i q) → Linked B P a n) :
    ∃ i, Prepared C T P B δ k H i q := by
  obtain ⟨v,a,e,f,u⟩ := exists_sender metric (bad:=C.lost T P δ k)
    live room timing long linked
    (fun _ _ length small _ => Catalog.segment metric (by omega) small)
  exact ⟨_,a,e,f,u⟩

theorem checkpoint (C : Catalog p) (T : Tables p) (metric : U.Measured δ g)
    (W : Intervals α) (room : P.cost δ 0+110*(H*δ)≤P.cost δ i)
    (inside : i+2*α≤P.last) (timing : width k≤B.limit.K)
    (long : 100*B.limit.K≤10*H)
    (linked : ∀ q, i≤q → q≤i+2*α → W.ready q → ∀ a n, a+n≤q →
      (∀ i, a≤i → i<a+n → P.InBand δ H i q) → Linked B P a n) :
    ∃ q, i≤q ∧ q≤i+2*α ∧ W.ready q ∧ ∃ j, Prepared C T P B δ k H j q := by
  obtain ⟨q,e,f,u⟩ := W.checkpoint i
  have g := Nat.le_trans f inside
  exact ⟨_,e,f,u,sender C T metric g (Nat.le_trans room (P.monotone δ e g)) timing long
    (linked q e f u)⟩

namespace Ports.Family
variable {d : Int} {D : Ports T n} (F : D.Family d)

/-- The partner sets on the side seeing the target may also
contain readings not stored in an address. They can depend on
the occurrence s in the family. -/
structure Observes (C : Catalog p) (δ k t : Nat) : Prop where
  central : ∀ s, F.near s → ∃ j W Z, Nonempty (C.Cites δ k t j W Z) ∧ T.admissible W Z j
  forEast : ∀ s j, F.onE s j → ∃ W Z, Nonempty (C.Cites δ k t j.goal W Z) ∧
    ((∀ r, F.back s r → T.past j.goal r) → T.admissible W Z j.goal)
  forWest : ∀ s j, F.onW s j → ∃ W Z, Nonempty (C.Cites δ k t j.goal W Z) ∧
    ((∀ r, F.ahead s r → T.tests j.goal r) → T.admissible W Z j.goal)

theorem charge {t : Nat} (h : F.Observes C δ k t) {s : Fin n} (e : F.real s) :
    C.loss T δ k t := by
  rcases e with c|⟨j,jw,hw⟩|⟨j,je,he⟩
  · obtain ⟨j,W,Z,⟨a⟩,ok⟩ := h.central s c
    exact a.lost ok
  · obtain ⟨W,Z,⟨a⟩,ok⟩ := h.forWest s j jw
    exact a.lost (ok hw)
  · obtain ⟨W,Z,⟨a⟩,ok⟩ := h.forEast s j je
    exact a.lost (ok he)

theorem success (ready : Prepared C T P B δ k H i q)
    (fields : F.Observes C δ k (P.cost δ i)) (cover : F.Covered)
    (enough : required p≤n) : ∃ s, F.free s := by
  obtain ⟨s,e⟩ := F.select cover enough
  exact ⟨s,e.resolve_right (fun g => ready.clear (F.charge fields g))⟩

end Ports.Family

end
end GSH.Beacon
