module

public import GSH.Dispatch.Instructions

@[expose] public section

/-!
A selected sender can always complete the ordinary step. The
named receipt for all starts applies equally to the command read
at a perturbed start within the clearance allowance.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec Mixed.Geom GSH.Avoider
open scoped Classical
noncomputable section
variable {I α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {p : Param} {P : GSH.Recall.Path A.line}
  {q i j a b c t x k r m n h : Nat} {θ : Bool}
  {U : Beacon.Tables p} {cat : Beacon.Catalog p} {B : Control.Book I}
  {length : Nat} {W : GSH.Recall.Intervals length} {post : Option Nat}

theorem Chosen.visible
    (sel : Chosen cat U P B W s.δ k i q post) (wide : 100≤p.L.H) :
    A.line.next (P.time i)<A.stop := by
  have m := A.metric
  have hi := m.cost_high (P.live _ (Nat.le_of_lt sel.live_left))
  have lo := sel.selected.band.1
  unfold GSH.Recall.Path.cost at lo
  have bigger := Nat.mul_le_mul_right s.δ wide
  have := m.pos
  change A.line.next (P.time i)<A.line.bound
  have := P.live _ sel.live
  by_cases e : A.line.next (P.time i)≤P.time q
  · omega
  have := A.line.ordered s.δ (show P.time q≤A.line.next (P.time i) by omega)
  omega

variable {span : Nat → Prop} {ports : Beacon.Ports U n} {F : Lists p}
  {J : Instructions ports M V} {input output : V} {action : HAction p M V}

structure Placed (A : Timeline T R s C L D) (p : Param) (x k a : Nat)
    (span : Nat → Prop) (θ : Bool) : Prop where
  ranks : Ranks p s.δ s.g
  large : p.L.d+100≤p.L.H
  places : Places A x k span θ a

theorem Chosen.ordinary (sel : Chosen cat U P B W s.δ k i q post)
    (bounds : Ranks p s.δ s.g) (wide : p.L.d+100≤p.L.H)
    (small : 4*(h+t+1)<s.g) :
    ∃ θ a, Placed A p (P.time i) t a
      (fun c => P.time i ≤ c ∧ c ≤ P.time i+h) θ := by
  obtain ⟨θ,a,all⟩ :=
    Places.ordinary (A:=A) sel.before (sel.visible (by omega)) small
  exact ⟨_,_,bounds,wide,all⟩

theorem Chosen.shifted (sel : Chosen cat U P B W s.δ k i q post)
    (bounds : Ranks p s.δ s.g) (wide : p.L.d+100≤p.L.H)
    (small : t≤s.R) (pure : GSH.Sites.Low s A.observed m r)
    (onset : m ≤ P.time i + 300*s.R) (late : P.time i+500*s.R≤r) :
    ∃ θ a, Placed A p (P.time i) t a (fun c => m≤c+300*s.R ∧ c+500*s.R≤r) θ := by
  obtain ⟨θ,a,all⟩ :=
    Places.wide sel.before (sel.visible (by omega)) small pure onset late
  exact ⟨_,_,bounds,wide,all⟩

theorem Placed.issue (placed : Placed A p (P.time i) t a span θ)
    (sel : Chosen cat U P B W s.δ k i q post)
    (ports : Beacon.Ports U n) (F : Lists p) (input output : V) (action : HAction p M V) :
    ∃ J : Instructions ports M V, J.For F P s.δ i q a post θ input output action :=
  sel.issue placed.ranks A.metric placed.large placed.places.window ports F θ input output action

def reading (A : Timeline T R s C L D) (v : Call p M V) (b x : Nat) :=
  v.1.data.options (key p A.line s.δ (A.offer b (bit s v.2)) x)

theorem Placed.correct (placed : Placed A p (P.time i) t a span θ)
    (ok : J.For F P s.δ i q a post θ input output action)
    (mem : span c) (l : b≤c+t) (u : c≤b+t) :
    directs P s.δ q (A.line.next (P.time i)) post
      (reading A J.call b (A.line.next (P.time i))) := by
  unfold reading
  rw [ok.angle,placed.places.near mem l u]
  exact ok.names _ placed.places.seen

end
end GSH.Dispatch
