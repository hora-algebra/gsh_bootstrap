module

public import GSH.Mixed.Geom.PanelMotion

@[expose] public section

/-! Two low arms on the same natural support but with
different physical names. Both claimed incidences survive,
even when their exposed counts already contain a turn. -/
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


variable {α' : k.Opening} {β' : k.Closing} {Z' : Panel W word T t}
namespace PanelRead

structure Double (k : First e) (B : Group A)
    (o : Run A → Prior → Incidence.Record D M V b Aux)
    (Z : Panel W word T t) (h₀ : Nat) (α : k.Opening) (β : k.Closing) : Prop where
  actual : Z.Actual o
  run : Z.run=B.run
  angle : Z.ref.kind.left ∧ Z.ref.kind.right
  stored : Z.ref.saved=⟨α,β.1,none,none,none,Z.data.extra⟩
  alone : Z.ref.Alone h₀ t

variable (data : PanelRead N W witness o)
    (ok : N.Left l) (name : N.name l.tag=.inl (α,β))
    (ok' : N.Right w) (name' : N.name w.tag=.inl (α',β'))
    (left : l.face.age N.s=B.x) (right : w.face.age N.s=B.y)
include data ok name ok' name' left right

theorem together (group : B.Good W word) (different : l.tag≠w.tag)
    (size : h₀≤80*g.base) (text : t=W.project word T o) :
    ∃ Z : Panel W word T t, Double k B o Z h₀ α β' := by
  obtain ⟨Z,act,same⟩ := Panel.at_run text group.1
  have cnt := data.contact group (src:=.long l) (tgt:=.long w) ok ok' left right
  have names := Reading.from_both cnt name name' different
  have stored := data.packet act
  rw [same,Reading.two _ _ _ _ names] at stored
  obtain ⟨x,y⟩ := data.flags (Z:=Z)
  rw [same,names] at x y
  have angle : Z.ref.kind.left ∧ Z.ref.kind.right := ⟨x,y⟩
  have active : Z.frame.kind≠.passive := (Kind.sides _).mpr (.inl angle.1)
  refine ⟨Z,act,same,angle,stored,⟨Panel.known size active,?_⟩,?_⟩
  · rintro ⟨other,match₀⟩
    exact Bool.noConfusion (angle.1.symm.trans match₀.roles.2.2.1)
  rintro ⟨other,match₀⟩
  exact Bool.noConfusion (angle.2.symm.trans match₀.roles.2.1)

end PanelRead
end
end GSH.Fixture

