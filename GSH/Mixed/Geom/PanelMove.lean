module

public import GSH.Mixed.Geom.PanelClass

@[expose] public section

/-! High receipts and departures carry the same unilateral
count observations to every raw splice. -/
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


theorem OffersWest.move (offer : OffersWest N W word a₀)
    (part : Fragment R word word' 0 a₀) : OffersWest N W word' a₀ := by
  rcases offer with ⟨s,i,align,key,lo,hi⟩|⟨F,l,γ,yes,left,last,valid,name,age⟩
  · exact Or.inl ⟨s,i,align,part.key key (by omega),lo,hi⟩
  obtain ⟨H,stem,live,here⟩ := part.stem yes last (e:=0) (by omega)
  exact Or.inr ⟨H,l,γ,live,by rw [stem.start];exact left,here,valid,name,by rw [stem.age];exact age⟩

theorem OffersEast.move (offer : OffersEast N W word a₀)
    (seen : Review R word word' a₀ b₀ g.G) (right : RightTest pin word a₀) :
    OffersEast N W word' b₀ := by
  have := W.margins
  have space : 1502*g.base*g.d≤g.G :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) g.room
  have small : 40*W.C*g.d≤g.G :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) space
  rcases offer with no|⟨F,tgt,yes,before,after,valid,miss,age⟩
  · exact Or.inl (seen.empty small no)
  have under : F.hi<a₀+g.G := by
    cases right.shape with
    | ordinary no =>
      have := no.excludes yes before
      have := Nat.mul_le_mul_left (40*W.C) yes.small
      omega
    | @extra H lit start endAt early _ =>
      have eq := lit.unique yes (by omega)
      subst H
      have := Nat.mul_le_mul_left (1502*g.base) yes.small
      omega
  obtain ⟨H,rim,good,start⟩ := seen.rim yes before (by omega) under
  have := rim.right
  have eq := rim.age pin.covariant yes (by have := yes.offset;have := yes.small;omega)
    good (by have := good.offset;have := good.small;omega)
  exact Or.inr ⟨H,tgt,good,start,by omega,valid,miss,age.trans eq⟩

theorem OffersEast.splice {rawTail : Word A} {H₀ : Trial.Cut A}
    (offer : OffersEast N W H₀.word H₀.b)
    (band : Trial.Band pin H₀) (east : Trial.East R H₀ rawTail)
    (same : Slide R word (H₀.apply rawTail) b₀ H₀.b) :
    OffersEast N W word b₀ := by
  have read := east.before.review (Nat.zero_le _) band.ahead
  exact offer.move (read.join (same.symm.review read.later)) band.right

end
end GSH.Fixture

