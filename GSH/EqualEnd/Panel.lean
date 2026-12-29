module

public import GSH.EqualEnd.Birth
public import GSH.Mixed.Geom.PanelU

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


open Geom Geom.Tape Cold EqualEnd
variable {g : RawScale} {R : Raw A g} {W : Geom.Control R}
    {word : Word A} {c₀ h₀ b₀ : Nat} {C₀ : Code A M}
    {o : Run A → Prior → Incidence.Record D M V b Aux}
    {t t' : Incidence.Program A M V D b Aux g.d}
    {A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {Z : Panel W word T t} {B : Group A} {tag : S.tag}


namespace PanelRead
theorem SingleU.reset (h : SingleU k B o Z h₀ c₀ α)
    (A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux))
    (size : h₀≤80*g.base) (wf : WellFormed h₀ t) :
    Birth A₀ t Z.left Z.rest Z.frame := by
  obtain ⟨_,_,ex⟩ := h.display
  exact Birth.from_actual A₀ wf ⟨Z.text,h.active,Z.ready.shorter size⟩
    ex.angle.1 ex.angle.2

theorem PaidU.exact (h : PaidU A₀ B o Z c₀ tag α t' b₀)
    (fit : Almanac.Sufficient k.lens A₀) :
    Receipt A₀ S t Z.ref (S.east tag) := by
  obtain ⟨_,_,ex⟩ := h.display.display
  obtain ⟨_,rhs,left,eq|⟨le,_,_⟩⟩ := ex.compressed fit
  · exact ⟨h.display.alone.1.1,by omega,h.paid,h.ready⟩
  exact ⟨h.display.alone.1.1,by omega,h.paid,h.ready⟩

theorem PaidU.new (h : PaidU A₀ B o Z c₀ tag α t' b₀)
    (fit : Almanac.Sufficient k.lens A₀)
    (last : Boundary.AtLast A₀) (fin : A₀.Final) (size : h₀≤80*g.base)
    (live : A₀.uFirst S t Z.stop≤Z.stop+headAt (cutSeal Z.rest).1) :
    let z := Cove.restart T h₀ Z.frame
    let actual := Cove.play T h₀ Z.frame Z.rest
    z.Alone h₀ actual ∧ Receipt A₀ S actual z (S.east tag) ∧
      A₀.uFirst S t Z.stop+z.output=A₀.uFirst S actual z.output+Z.stop := by
  have birth := h.display.reset A₀ size h.ready.1
  exact ⟨birth.single h.display.alone,birth.received last fin (h.exact fit) live⟩

end PanelRead
end
end GSH.Fixture

