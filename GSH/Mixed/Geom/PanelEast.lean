module

public import GSH.Mixed.Geom.PanelSide

@[expose] public section

/-! Lone V at an actual arrival from a long or a short
high sender. A short sender is always nonnegative here,
since the additional pads meet the aligned residue. -/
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

variable {issued : Option (Incidence.Origin b V)}
    (fit : Almanac.Sufficient k.lens A₀) (size : h₀≤80*g.base) (positive : 0<h₀)
    (text : t=W.project word T o)
    (west : Trial.WestBand pin word a₀) (link : Group.ToLow W word a₀ B)
include fit size positive text west link

theorem received (recv : Group.Receiver W word B)
    (display : ∀ {Z : Panel W word T t} {c₀ : Nat}, Z.Actual o → Z.run=B.run →
      Z.fromRight B.x=(c₀:Int) → c₀≤Z.stop →
      Z.ref.saved.right=β.1 ∧ Z.ref.saved.source=issued ∧
      ∃ j, Almanac.ExposedV k.lens Z.ref c₀ B.x B.run.q j brief) :
    ∃ (Z : Panel W word T t) (c₀ : Nat), SingleV k B o Z h₀ c₀ β brief issued ∧
      Departure pin word t T (a₀-Trial.reach g) a₀ c₀ := by
  obtain ⟨Z,c₀,act,same,active,pos,past,far,dep⟩ :=
    recv.departure west.left.shape link west.cover text
  obtain ⟨value,src,j,read⟩ := display act same pos (by omega)
  have room : a₀-Trial.reach g+3*g.d<a₀ := by
    have := west.back
    have := Trial.room W
    have := g.positive
    unfold Trial.reach at *
    omega
  exact ⟨Z,c₀,⟨recv,act,same,active,pos,past,far,value,src,⟨j,read⟩,
    recv.alone west.left.shape link west.cover room act same (east fit same read)
      size positive⟩,dep⟩

variable (data : PanelRead N W witness o) (group : B.Good W word)
    (ok' : N.Right w) (name : N.name w.tag=.inl (α,β)) (age : w.face.age N.s=B.y)
include data group ok' name age

theorem received_short (x : B.x≤2*W.pre) :
    ∃ (Z : Panel W word T t) (c₀ : Nat), SingleV k B o Z h₀ c₀ β (some B.x) none ∧
      Departure pin word t T (a₀-Trial.reach g) a₀ c₀ := by
  have ok : (Sender.short (M:=N) B.x).valid := by
    have := data.early
    exact ⟨by omega,by omega⟩
  have recv := data.receiver group ok rfl ok' name (Sender.literal ..) age
  have cnt := data.contact group (tgt:=.long w) ok ok' (Sender.literal ..) age
  exact received fit size positive text west link recv
    (fun act same => data.shortV act same cnt name)

theorem received_long (ok : N.Left l) (tag : N.name l.tag=.inr γ)
    (x : l.face.age N.s=B.x) :
    ∃ (Z : Panel W word T t) (c₀ : Nat), SingleV k B o Z h₀ c₀ β none (some (origin b γ)) ∧
      Departure pin word t T (a₀-Trial.reach g) a₀ c₀ := by
  have no : (Sender.long (M:=N) l).inc=none := by rw [Sender.inc,tag];rfl
  have recv := data.receiver group (src:=.long l) ok no ok' name x age
  have cnt := data.contact group (src:=.long l) (tgt:=.long w) ok ok' x age
  exact received fit size positive text west link recv
    (fun act same => data.longV act same cnt tag name x)

end PanelRead
end
end GSH.Fixture


