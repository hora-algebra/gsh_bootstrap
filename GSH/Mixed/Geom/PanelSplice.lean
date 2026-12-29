module

public import GSH.Mixed.Geom.PanelLink

@[expose] public section

/-! Full actual mixed exposures at every concatenation of
an arbitrary accepted low and arbitrary accepted high. -/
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
open GSH.Pay
variable {H₀ H₁ : Trial.Cut A} {rawPad rawTail : Word A}
    {B' Q' : Group A}




variable (data : PanelRead N W witness o)
    (fit : Almanac.Sufficient k.lens A₀) (size : h₀≤80*g.base) (positive : 0<h₀)
    (text : t=W.project (H₀.join rawPad rawTail) T o)
    (pads : Iter R.pad rawPad) (east : Trial.East R H₁ rawTail)
include data fit size positive text pads east

theorem spliced_u (low : LowLeft N W H₀ B l α)
    (high : Trial.Band pin H₁) (offer : OffersEast N W H₁.word H₁.b) :
    Trial.EastBand pin (H₀.join rawPad rawTail) (H₀.resume rawPad) ∧ LitSuffix T W (H₀.join rawPad rawTail) (H₀.resume rawPad) o t ∧
    ∃ (B' : Group A) (Z : Panel W (H₀.join rawPad rawTail) T t),
      Trial.WestLow W (H₀.join rawPad rawTail) H₀.a B B' ∧ Group.ToHigh W (H₀.join rawPad rawTail) B' (H₀.resume rawPad) ∧
      SingleU k B' o Z h₀ (W.coord (H₀.join rawPad rawTail) (H₀.resume rawPad)) α := by
  have same := H₀.given rawPad rawTail H₁ pin.covariant
  have band := high.received east same
  obtain ⟨B',lit,link,x⟩ := low.send pads rawTail pin.covariant
  obtain ⟨tgt,ok,miss,y⟩ := (offer.splice high east same).find data lit.west.good link
  obtain ⟨β,name⟩ := low.named
  obtain ⟨suffix,Z,owed⟩ := data.sent lit.west.good fit size positive text low.valid name
    ok miss x y band link
  exact ⟨band,suffix,B',Z,lit,link,owed⟩

theorem spliced_v (high : Trial.Band pin H₀) (offer : OffersWest N W H₀.word H₀.a)
    (low : LowRight N W H₁ Q w β) :
    Trial.WestBand pin (H₀.join rawPad rawTail) H₀.a ∧
    ∃ (Q' : Group A) (Z : Panel W (H₀.join rawPad rawTail) T t) (c₀ : Nat),
      Trial.EastLow W (H₀.join rawPad rawTail) H₁.b (H₀.resume rawPad) Q Q' ∧ Group.ToLow W (H₀.join rawPad rawTail) H₀.a Q' ∧
      Departure pin (H₀.join rawPad rawTail) t T (H₀.a-Trial.reach g) H₀.a c₀ ∧
      ((Q'.x≤2*W.pre ∧ SingleV k Q' o Z h₀ c₀ β (some Q'.x) none) ∨
      ∃ (l : N.Arm) (γ : k.Label), N.Left l ∧ N.name l.tag=.inr γ ∧
        l.face.age N.s=Q'.x ∧ Q'.first R=H₀.a ∧
        SingleV k Q' o Z h₀ c₀ β none (some (origin b γ))) := by
  have band := high.sent rawPad rawTail
  obtain ⟨Q',lit,link,y⟩ := low.receive pads east H₀ pin.covariant
  have moved := offer.move (H₀.western R rawPad rawTail)
  obtain ⟨α,name⟩ := low.named
  refine ⟨band,Q',?_⟩
  rcases moved.find lit.east.good link with short | ⟨l,γ,valid,tag,age,pos⟩
  · obtain ⟨Z,c₀,owed,dep⟩ := data.received_short fit size positive text band link
      lit.east.good low.valid name y short
    exact ⟨Z,c₀,lit,link,dep,.inl ⟨short,owed⟩⟩
  obtain ⟨Z,c₀,owed,dep⟩ := data.received_long fit size positive text band link
    lit.east.good low.valid name y valid tag age
  exact ⟨Z,c₀,lit,link,dep,.inr ⟨l,γ,valid,tag,age,pos,owed⟩⟩

end PanelRead
end
end GSH.Fixture


