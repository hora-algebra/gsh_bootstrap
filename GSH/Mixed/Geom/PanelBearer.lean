module

public import GSH.Mixed.Geom.PanelRoute
public import GSH.Mixed.Geom.WestActual

@[expose] public section

/-! Retain the actual issuing high tag. At a long V exposure the entire
issuing count arm comes from this tag, while at a short exposure the same
tag names a candidate in the physical west search. -/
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


inductive PhysicalWest (N : r.System Y c) (pin : Pins W) (word : Word A)
    (s : GSH.Sites.Scale) (base a₀ : Nat) (tag : S.tag) : Prop where
  | direct {v : Int} :
      (∃ i, s.g=g.d+1 ∧ rawKey R word s i ∧
        a₀+2*g.d≤i+2*W.pre ∧ i+20*s.g+30*g.d≤a₀) →
      S.B.west tag v → (a₀:Int)=base+v →
      PhysicalWest N pin word s base a₀ tag
  | moved {u δ : Int} {F : Run A} {l : N.Arm} {γ : k.Label} :
      Shifted pin word a₀ F → F.lo+2*W.pre+2*g.d≤a₀ → F.lo≤base+100*s.R →
      N.Left l → N.name l.tag=.inr γ → l.face.age N.s=F.leftAge R a₀ →
      γ.tag=tag → γ.lead=(base:Int)-F.start R →
      S.B.west tag u → 0<δ → (a₀:Int)=base+u+δ*(r.circuit N).step →
      Mix.Guards.Lift (r.circuit N).reg.book (r.circuit N).reg.m δ tag u →
      PhysicalWest N pin word s base a₀ tag

namespace PhysicalWest
variable (west : PhysicalWest N pin word s base a₀ tag)
include west

theorem splice (part : Fragment R word word' 0 a₀) :
    PhysicalWest N pin word' s base a₀ tag := by
  cases west with
  | direct key arm cut =>
    obtain ⟨i,align,lit,lo,hi⟩ := key
    exact .direct ⟨i,align,part.key lit (by omega),lo,hi⟩ arm cut
  | moved phase span onset valid name age label lead arm pos cut lift =>
    obtain ⟨H,stem,shift⟩ := part.shifted phase span
    exact .moved shift (by rw [stem.start];exact span) (by rw [stem.start];exact onset)
      valid name (by rw [stem.age];exact age) label (by rw [stem.starts];exact lead)
      arm pos cut lift

theorem select (group : B.Good W word) (link : Group.ToLow W word a₀ B) :
    B.x≤2*W.pre ∨
      ∃ (l : N.Arm) (γ : k.Label), N.Left l ∧ N.name l.tag=.inr γ ∧
        l.face.age N.s=B.x ∧ B.first R=a₀ ∧ γ.tag=tag ∧ γ.lead=(base:Int)-B.run.start R ∧
          B.run.lo≤base+100*s.R := by
  have := W.wide
  by_cases short : B.x≤2*W.pre
  · exact .inl short
  have pos : B.first R=a₀ := by
    cases link with
    | direct p => exact p
    | pads _ _ h => have := h.ages;omega
  have := group.bounds
  have first := Group.Good.left_length B R
  have wide : B.run.lo+2*g.d≤a₀ := by
    have := Nat.le_mul_of_pos_right B.x group.1.positive
    omega
  cases west with
  | direct key _ _ =>
    obtain ⟨i,align,lit,lo,hi⟩ := key
    have := Nat.le_mul_of_pos_right B.x group.1.positive
    exact False.elim (group.1.no_key align (by omega) (by omega) lit)
  | moved phase span onset valid name age label lead _ _ _ _ =>
    have := phase.live
    have same := phase.support.unique group.1 (by omega)
    rw [same,←pos,group.ages.1] at age
    rw [same] at lead onset
    exact .inr ⟨_,_,valid,name,age,pos,label,lead,onset⟩

end PhysicalWest
end PanelRead
end
end GSH.Fixture
