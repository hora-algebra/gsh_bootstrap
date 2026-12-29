module

public import GSH.Dispatch.Address

@[expose] public section

/-!
Choose the common receiving visit and the high sender with the
actual post, before computing any spare addresses. All starts
and all lists of physical witnesses admitted by the hypotheses
may then be used, including new starts after a long-prefix loss.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec Recall
open scoped Classical
noncomputable section
variable {I M V : Type} {A : Line} {p : Param} {P : Path A} {B : Control.Book I}
  {q i j a t x k s δ g h : Nat} {C : Beacon.Catalog p} {U : Beacon.Tables p}
open Opportunity

variable {length : Nat} {W : Intervals length} {post : Option Nat}

def claimed (p : Param) (P : Path A) (W : Intervals length) (q : Nat) : Option Nat → Prop
  | none => W.free q
  | some j => (∃ a, W.wins a ∧ a.issued q ∧ a.kind = .low) ∧ P.Witness p.L.R p.L.d j q

structure Chosen (C : Beacon.Catalog p) (U : Beacon.Tables p)
    (P : Path A) (B : Control.Book I) (W : Intervals length)
    (δ k i q : Nat) (post : Option Nat) : Prop where
  selected : Beacon.Prepared C U P B δ k p.L.H i q
  live : q≤P.last
  receive : claimed p P W q post

theorem choose (C : Beacon.Catalog p) (U : Beacon.Tables p)
    (P : Path A) (B : Control.Book I) (W : Intervals length)
    (metric : A.Measured δ g) (room : P.cost δ 0+110*(p.L.H*δ)≤P.cost δ t)
    (inside : t+2*length≤P.last) (timing : width k≤B.limit.K)
    (long : 100*B.limit.K≤10*p.L.H)
    (linked : ∀ q, t≤q → q≤t+2*length → W.ready q → ∀ a n, a+n≤q →
      (∀ i, a≤i → i<a+n → P.InBand δ p.L.H i q) → Linked B P a n)
    (actual : ∀ q, t≤q → q≤t+2*length → ∀ a, W.wins a → a.issued q → a.kind = .low →
      ∃ j, P.Witness p.L.R p.L.d j q) :
    ∃ q, t≤q ∧ q≤t+2*length ∧ ∃ i post, Chosen C U P B W δ k i q post := by
  obtain ⟨q,l,r,ready,i,good⟩ :=
    Beacon.checkpoint C U metric W room inside timing long linked
  refine ⟨q,l,r,i,?_⟩
  rcases ready with free|⟨a,wins,issued,low⟩
  · exact ⟨none,good,by omega,free⟩
  · obtain ⟨j,used⟩ := actual q l r a wins issued low
    exact ⟨some j,good,by omega,⟨a,wins,issued,low⟩,used⟩

namespace Chosen
variable (sel : Chosen C U P B W δ k i q post)
include sel

theorem fields (bounds : Ranks p δ g) (metric : A.Measured δ g)
    (wide : p.L.d+100≤p.L.H) (start : Window A δ (P.time i) a) :
    ∃ fields : Rank p → HName p, optionsOK P δ q a post fields := by
  apply appointments bounds metric wide sel.selected.band sel.live start
  intro j e
  subst post
  exact sel.receive.2

theorem spare {n : Nat} {D : Beacon.Ports U n} {d : Int}
    (F : D.Family d) (obs : F.Observes C δ k (P.cost δ i))
    (cover : F.Covered) (enough : Beacon.Ports.required p≤n) : ∃ s, F.free s :=
  F.success sel.selected obs cover enough

theorem reached : P.time i < P.time q := P.strict sel.selected.before sel.live
theorem live_left : i<P.last := Nat.lt_of_lt_of_le sel.selected.before sel.live
theorem before : A.site (P.time i) := P.atSite i (Nat.le_of_lt sel.live_left)
theorem after : A.site (P.time q) := P.atSite q sel.live

end Chosen
end
end GSH.Dispatch
