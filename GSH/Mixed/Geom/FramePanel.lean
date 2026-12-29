module

public import GSH.Mixed.Geom.FrameEast

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}


open Geom Geom.Tape Cold Machine
variable {g : RawScale} {R : Raw A g} {W : Geom.Control R} {pin : Pins W}
    {word word' : Word A} {j₀ i₀ a₀ c₀ n₀ h₀ b₀ : Nat} {C₀ : Code A M}
    {o : Run A → Prior → Incidence.Record D M V b Aux}
    {t : Incidence.Program A M V D b Aux g.d}
    {A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {Z : Panel W word T t} {Q B : Group A}

namespace PanelRead
variable {base window : Nat} {tag : S.tag}

variable {brief : Option Int} {issued : Option (Incidence.Origin b V)}
    {o' : Run A → Prior → Incidence.Record D M V b Aux}
    {t' : Incidence.Program A M V D b Aux g.d}

open GSH.Pay
variable {H₀ H₁ : Trial.Cut A} {rawPad rawTail : Word A}
    {B' Q' : Group A}
    {ok' : WellFormed h₀ t'} {cmd : Instructions D M V} {req : Dispatch.Lists p}
    {target cost : Nat} {turn : Bool} {slot : Fin n} {d₀ : Int}
    {opt : Fin n → Int → Prop}




namespace PaidV
open GSH.Relocation
variable {p₀ q₀ z₀ x₀ : Incidence.Program A M V D b Aux g.d}
variable (paid : PaidV N A₀ B o Z i₀ c₀ tag β)
variable {hit : PortRef A M V D b Aux g.d}
include paid


theorem spelling
    (e : ShortV A₀ p₀ q₀ t i₀ Z.ref)
    (m : ReceiptV A₀ S (r.circuit N).reg (r.circuit N).step t (z₀++(cutSeal q₀).1)
      i₀ j₀ (headAt p₀) (headAt z₀) Z.ref hit)
    (size : h₀≤80*g.base) (history : History h₀ z₀) :
    ∃ x, History h₀ x ∧ Z.left=p₀++x ∧ q₀=x++Z.frame.emit++Z.rest ∧ History h₀ (z₀++x) ∧
      hit=Cove.name (z₀++x) Z.frame ∧
      z₀++(cutSeal q₀).1=z₀++x++Z.frame.emit++PortFront.remaining Z.frame Z.rest := by
  obtain ⟨_,_,v⟩ := paid.display
  exact m.spelling e history ⟨Z.text,v.active,Z.ready.shorter size⟩ rfl

theorem presented
    (m : ReceiptV A₀ S (r.circuit N).reg (r.circuit N).step t (z₀++(cutSeal q₀).1)
      i₀ j₀ (headAt p₀) (headAt z₀) Z.ref hit)
    (pos : i₀+headAt z₀=j₀+headAt p₀) (early : i₀≤c₀) :
    ∃ j brief, Almanac.ExposedV k.lens hit (j₀+(c₀-i₀)) B.x B.run.q j brief ∧
      (B.run.q:Int)=(hit.data.val.q.val:Int) := by
  obtain ⟨brief,_,v⟩ := paid.display
  obtain ⟨j,visible⟩ := v.display
  refine ⟨j,brief,m.shift.exposed visible (by omega),?_⟩
  rw [←v.run,←m.shift.data]
  change (Z.run.q:Int)=(Z.frame.q.val:Int)
  rw [Panel.frame,Z.ok.frame_q]

end PaidV
end PanelRead
end
end GSH.Fixture

