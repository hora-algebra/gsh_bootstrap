module

public import GSH.Mixed.Geom.PanelPair

@[expose] public section

/-! Unlike supports on a low-to-low splice form an actual
matched pair. This holds whether or not a pad chain occurs
and whether or not the two original low tags agree. -/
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

structure Adjoining (k : First e) (B Q : Group A)
    (o : Run A → Prior → Incidence.Record D M V b Aux)
    (Z Z' : Panel W word T t) (h₀ c₀ : Nat) (α : k.Opening) (β : k.Closing) : Prop where
  pair : Group.Pair W word B Q
  sender : Z.Actual o
  receiver : Z'.Actual o
  first : Z.run=B.run
  last : Z'.run=Q.run
  fromLeft : Z.fromLeft B.y=(c₀:Int)
  fromRight : Z'.fromRight Q.x=(c₀:Int)
  west : Z.ref.saved.left=α
  east : Z'.ref.saved.right=β.1
  opening : ∃ brief j, Almanac.ExposedU k.lens Z.ref c₀ B.y B.run.q j brief
  closing : ∃ j, Almanac.ExposedV k.lens Z'.ref c₀ Q.x Q.run.q j (some Q.x)
  close : Z.stop≤c₀ ∧ c₀≤Z.stop+3*g.d ∧ Z'.start≤c₀ ∧ c₀≤Z'.start+2*g.d
  matched : Z.ref.Mate Z'.ref h₀ t

variable (data : PanelRead N W witness o)
    (ok : N.Left l) (name : N.name l.tag=.inl (α,β))
    (ok' : N.Right w) (name' : N.name w.tag=.inl (α',β'))
    (left : l.face.age N.s=B.x) (right : w.face.age N.s=Q.y)
    (link : Group.Between W word B Q)
include data ok name ok' name' left right link

theorem edges :
    Group.Pair W word B Q ∧
      (Receiver.short (M:=N) B.y).valid ∧ (Sender.short (M:=N) Q.x).valid := by
  have facts : B.Good W word ∧ Q.Good W word ∧ B.y<2*g.d ∧ Q.x<2*g.d := by
    cases link with
    | direct h => exact ⟨h.left,h.right,h.ages⟩
    | pads h _ h' => exact ⟨h.left,h'.right,h.ages.1,h'.ages.2⟩
  have := W.wide
  have := W.margins
  have := data.early
  have := data.count
  have a : (Receiver.short (M:=N) B.y).valid := ⟨by omega,by omega⟩
  have b : (Sender.short (M:=N) Q.x).valid := ⟨by omega,by omega⟩
  exact ⟨⟨data.sender facts.1 ok name a rfl left (Receiver.literal ..),
    data.receiver facts.2.1 b rfl ok' name' (Sender.literal ..) right,link⟩,a,b⟩


theorem paired (fit : Almanac.Sufficient k.lens A₀)
    (size : h₀≤80*g.base) (text : t=W.project word T o) :
    ∃ (Z Z' : Panel W word T t) (c₀ : Nat), Adjoining k B Q o Z Z' h₀ c₀ α β' := by
  obtain ⟨pair,a,b⟩ := data.edges ok name ok' name' left right link
  obtain ⟨Z,Z',act,act',same,same',eq,p,q,p',q'⟩ := pair.contacts text
  let c₀ := (Z.fromLeft B.y).toNat
  have pos : Z.fromLeft B.y=(c₀:Int) := by unfold c₀;omega
  have pos' := eq.symm.trans pos
  have vl := data.contact pair.send.good (src:=.long l) ok a left (Receiver.literal ..)
  have vr := data.contact pair.recv.good (tgt:=.long w) b ok' (Sender.literal ..) right
  have := pair.send.long same
  have := W.scales
  have := g.positive
  have lo : Z.start+1≤c₀ := by omega
  have enter : Z'.prior.out≤Q.first R := by
    have := Z'.raw_right same'
    have h : Z'.prior.out≤Z'.first := Z'.ok.early.1
    omega
  have := pair.recv.long same' enter
  obtain ⟨l₀,brief,j,read⟩ := data.singleU act same vl name rfl (Receiver.literal ..) pos lo
  obtain ⟨r₀,_,j',read'⟩ := data.shortV act' same' vr name' pos' (by omega)
  exact ⟨Z,Z',c₀,pair,act,act',same,same',pos,pos',l₀,r₀,⟨brief,j,read⟩,⟨j',read'⟩,
    ⟨by omega,by omega,by omega,by omega⟩,pair.matches act act' same same'
      (west fit same read) (east fit same' read') read'.angle.1 size⟩

end PanelRead
end
end GSH.Fixture

