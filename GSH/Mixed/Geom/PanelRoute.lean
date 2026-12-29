module

public import GSH.Mixed.Geom.PanelSplice

@[expose] public section

/-! Complete classification of numerical cases on an actual
low-low splice. Only the last alternative requires the
independent verification for an agreeing tag. -/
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

omit positive in
theorem spliced_low (cov : OffsetCovariant R)
    (low : LowLeft N W H₀ B l α) (high : LowRight N W H₁ Q w β) :
    ∃ B' Q', Trial.WestLow W (H₀.join rawPad rawTail) H₀.a B B' ∧
      Trial.EastLow W (H₀.join rawPad rawTail) H₁.b (H₀.resume rawPad) Q Q' ∧
      ((∃ (Z Z' : Panel W (H₀.join rawPad rawTail) T t) (c₀ : Nat),
        Adjoining k B' Q' o Z Z' h₀ c₀ α β) ∨
      (B'=Q' ∧ l.tag≠w.tag ∧
        ∃ Z : Panel W (H₀.join rawPad rawTail) T t, Double k B' o Z h₀ α β) ∨
      (B'=Q' ∧ N.Pair l w ∧
        N.Contact (B'.run.count R) B'.z (.long l) (.long w) ∧
        l.face.age N.s=B'.x ∧ w.face.age N.s=B'.y)) := by
  have same := H₀.given rawPad rawTail H₁ cov
  obtain ⟨X,h,f⟩ := low.division.sent rawPad rawTail
  obtain ⟨Y,h',f'⟩ := high.division.received east same
  obtain ⟨B',Q',west,right,s₀,s₁,x,y,link⟩ :=
    Group.contact h.west h'.east cov f f' (H₀.sequence rawPad) (H₀.pads _ _ pads)
  have x₀ : l.face.age N.s=B'.x := by rw [x,h.same];exact low.age
  have y₀ : w.face.age N.s=Q'.y := by rw [y,h'.same];exact high.age
  refine ⟨B',Q',⟨west,by rw [s₀];exact h.stem,x.trans h.same⟩,
    ⟨right,by rw [s₁];exact h'.rim,y.trans h'.same⟩,?_⟩
  obtain ⟨_,name⟩ := low.named
  obtain ⟨_,name'⟩ := high.named
  rcases link with rfl | hit
  · right
    by_cases matched : l.tag=w.tag
    · exact .inr ⟨rfl,⟨low.valid,high.valid,matched⟩,
        data.contact west.good low.valid high.valid x₀ y₀,x₀,y₀⟩
    exact .inl ⟨rfl,matched,data.together low.valid name high.valid name'
      x₀ y₀ west.good matched size text⟩
  exact .inl (data.paired low.valid name high.valid name' x₀ y₀ hit fit size text)

end PanelRead
end
end GSH.Fixture

