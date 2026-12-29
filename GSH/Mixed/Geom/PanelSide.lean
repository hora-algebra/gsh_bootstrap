module

public import GSH.Mixed.Geom.PanelExact

@[expose] public section

/-! A mixed contact supplies either a lone U with a protected
east line or a lone V with the physical departure from its
actual west line. -/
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

variable {brief : Option Int}

namespace PanelRead

structure SingleU (k : First e) (B : Group A)
    (o : Run A → Prior → Incidence.Record D M V b Aux)
    (Z : Panel W word T t) (h₀ c₀ : Nat) (α : k.Opening) : Prop where
  sender : Group.Sender W word B
  actual : Z.Actual o
  run : Z.run=B.run
  active : Z.frame.kind≠.passive
  atCut : Z.fromLeft B.y=(c₀:Int)
  past : Z.start+90*g.base≤c₀
  near : c₀≤Z.stop+3*g.d
  saved : Z.ref.saved.left=α
  display : ∃ brief j, Almanac.ExposedU k.lens Z.ref c₀ B.y B.run.q j brief
  alone : Z.ref.Alone h₀ t

structure SingleV (k : First e) (B : Group A)
    (o : Run A → Prior → Incidence.Record D M V b Aux)
    (Z : Panel W word T t) (h₀ c₀ : Nat) (β : k.Closing)
    (brief : Option Int) (issued : Option (Incidence.Origin b V)) : Prop where
  receiver : Group.Receiver W word B
  actual : Z.Actual o
  run : Z.run=B.run
  active : Z.frame.kind≠.passive
  atCut : Z.fromRight B.x=(c₀:Int)
  past : Z.start≤c₀
  far : c₀+90*g.base≤Z.stop
  saved : Z.ref.saved.right=β.1
  source : Z.ref.saved.source=issued
  display : ∃ j, Almanac.ExposedV k.lens Z.ref c₀ B.x B.run.q j brief
  alone : Z.ref.Alone h₀ t

variable (data : PanelRead N W witness o) (group : B.Good W word)
    (fit : Almanac.Sufficient k.lens A₀) (size : h₀≤80*g.base) (positive : 0<h₀)
    (text : t=W.project word T o)
include data group fit size positive text

theorem sent (ok : N.Left l) (name : N.name l.tag=.inl (α,β))
    (ok' : tgt.valid) (no : tgt.inc=none)
    (x : l.face.age N.s=B.x) (y : tgt.age=B.y)
    (east : Trial.EastBand pin word a₀) (link : Group.ToHigh W word B a₀) :
    LitSuffix T W word a₀ o t ∧
    ∃ Z : Panel W word T t, SingleU k B o Z h₀ (W.coord word a₀) α := by
  have send := data.sender group ok name ok' no x y
  have cnt := data.contact group (src:=.long l) ok ok' x y
  obtain ⟨Z,act,same,active,pos,past,near,_⟩ :=
    send.present east.right link east.cover.guard text
  have := W.scales
  have := Trial.room W
  have := g.positive
  obtain ⟨value,brief,j,read⟩ := data.singleU act same cnt name no y pos (by omega)
  exact ⟨send.light east link text,Z,send,act,same,active,pos,past,near,value,⟨brief,j,read⟩,
    send.alone east.right link east.cover.guard (by omega) east.quiet.quiet act same
      (west fit same read) size positive⟩

end PanelRead
end
end GSH.Fixture

