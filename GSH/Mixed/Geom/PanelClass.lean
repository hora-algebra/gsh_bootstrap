module

public import GSH.Mixed.Geom.PanelEast

@[expose] public section

/-! If the aligned mixed seam does not use a short
reading, the high supplied physical arm is necessarily the
one measured on this support. Additional pad components
cannot occur at a long reading. -/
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


def OffersEast (N : r.System Y c) (W : Geom.Control R) (word : Word A) (a₀ : Nat) : Prop :=
  NoPrefix W word a₀ ∨
  ∃ (F : Run A) (tgt : N.Receiver), F.Yes R word 0 ∧ F.lo≤a₀ ∧ a₀+2*g.d≤F.hi ∧
    tgt.valid ∧ tgt.inc=none ∧ tgt.age=F.rightAge R a₀

def OffersWest (N : r.System Y c) (W : Geom.Control R) (word : Word A) (a₀ : Nat) : Prop :=
  (∃ (s : GSH.Sites.Scale) (i : Nat), s.g=g.d+1 ∧ rawKey R word s i ∧
      a₀+2*g.d≤i+2*W.pre ∧ i+20*s.g+30*g.d≤a₀) ∨
  ∃ (F : Run A) (l : N.Arm) (γ : k.Label), F.Yes R word 0 ∧ F.lo+2*g.d≤a₀ ∧
    a₀≤F.hi ∧ N.Left l ∧ N.name l.tag=.inr γ ∧ l.face.age N.s=F.leftAge R a₀

theorem OffersEast.find (offer : OffersEast N W word a₀) (data : PanelRead N W witness o)
    (group : B.Good W word) (link : Group.ToHigh W word B a₀) :
    ∃ tgt : N.Receiver, tgt.valid ∧ tgt.inc=none ∧ tgt.age=B.y := by
  have := W.margins
  by_cases short : B.y≤40*W.C
  · exact ⟨.short B.y,⟨by omega,by have := data.count;omega⟩,rfl,Receiver.literal ..⟩
  have pos : B.last R=a₀ := by
    cases link with
    | direct p => exact p
    | pads h _ _ => have := h.ages;omega
  have := group.bounds
  have last := group.right_length
  have wide : a₀+2*g.d≤B.run.hi := by
    have := Nat.le_mul_of_pos_right B.y group.1.positive
    omega
  rcases offer with no | ⟨F,tgt,yes,l,h,valid,miss,age⟩
  · have := no.excludes group.1 (by omega)
    have := Nat.mul_le_mul_right B.run.q (show 40*W.C≤B.y by omega)
    omega
  have same := yes.unique group.1 (by omega)
  rw [same,←pos,group.ages.2] at age
  exact ⟨tgt,valid,miss,age⟩


theorem OffersWest.find (offer : OffersWest N W word a₀)
    (group : B.Good W word) (link : Group.ToLow W word a₀ B) :
    B.x≤2*W.pre ∨
      ∃ (l : N.Arm) (γ : k.Label), N.Left l ∧ N.name l.tag=.inr γ ∧
        l.face.age N.s=B.x ∧ B.first R=a₀ := by
  have := W.wide
  by_cases short : B.x≤2*W.pre
  · exact Or.inl short
  have pos : B.first R=a₀ := by
    cases link with
    | direct p => exact p
    | pads _ _ h => have := h.ages;omega
  have := group.bounds
  have first := Group.Good.left_length B R
  have wide : B.run.lo+2*g.d≤a₀ := by
    have := Nat.le_mul_of_pos_right B.x group.1.positive
    omega
  rcases offer with ⟨s,i,align,key,lo,hi⟩|⟨F,l,γ,yes,left,last,valid,name,age⟩
  · have := Nat.le_mul_of_pos_right B.x group.1.positive
    exact False.elim (group.1.no_key align (by omega) (by omega) key)
  have same := yes.unique group.1 (by omega)
  rw [same,←pos,group.ages.1] at age
  exact Or.inr ⟨l,γ,valid,name,age,pos⟩

end
end GSH.Fixture

