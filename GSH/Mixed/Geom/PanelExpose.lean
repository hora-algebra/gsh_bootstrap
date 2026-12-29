module

public import GSH.Mixed.Geom.PanelArms

@[expose] public section

/-! The real panel in the ordered tape has exactly the
display, incidence and participant read by the compiler.
This includes the signed nominal start of a deep single V. -/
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
variable (data : PanelRead N W witness o)
    (act : Z.Actual o) (same : Z.run=B.run)
include data act same

theorem singleU (cnt : N.Contact (B.run.count R) z (.long l) tgt)
    (name : N.name l.tag=.inl (α,β)) (none₀ : tgt.inc=none)
    (age : tgt.age=B.y)
    (pos : Z.fromLeft B.y=(c₀:Int)) (far : Z.start+1≤c₀) :
    Z.ref.saved.left=α ∧
    ∃ brief j, Almanac.ExposedU k.lens Z.ref c₀ B.y B.run.q j brief := by
  obtain ⟨brief,j,pic,eq⟩ := Reading.y_picture witness b B.run.q Z.data.extra cnt name none₀
  rw [age] at pic
  have value := data.packet act
  rw [same,eq] at value
  obtain ⟨x,y⟩ := data.flags (Z:=Z)
  rw [same,Reading.from_left cnt name none₀] at x y
  have := Z.ok.run.small
  have := Z.ok.run.positive
  have bounds : 0<B.run.q ∧ B.run.q≤g.d := by rw [←same];omega
  refine ⟨by rw [value],brief,j,⟨x,y⟩,by omega,by omega,pic,by rw [value],?_,far⟩
  rw [Z.ref_right,←pos,Panel.fromLeft,same]

theorem shortV (cnt : N.Contact (B.run.count R) z (.short B.x) (.long w))
    (name : N.name w.tag=.inl (α,β))
    (pos : Z.fromRight B.x=(c₀:Int)) (far : c₀≤Z.stop) :
    Z.ref.saved.right=β.1 ∧ Z.ref.saved.source=none ∧
    ∃ j, Almanac.ExposedV k.lens Z.ref c₀ B.x B.run.q j (some B.x) := by
  obtain ⟨j,pic,eq⟩ := Reading.x_short witness b B.run.q Z.data.extra cnt name (by omega)
  have value := data.packet act
  rw [same,eq] at value
  obtain ⟨x,y⟩ := data.flags (Z:=Z)
  rw [same,Reading.from_right cnt name rfl] at x y
  have := Z.ok.run.small
  have := Z.ok.run.positive
  have bounds : 0<B.run.q ∧ B.run.q≤g.d := by rw [←same];omega
  refine ⟨by rw [value],by rw [value],j,⟨x,y⟩,by omega,by omega,pic,by rw [value],?_,far⟩
  rw [Z.ref_left,←pos,Panel.fromRight,same]


theorem longV (cnt : N.Contact (B.run.count R) z (.long l) (.long w))
    (tag : N.name l.tag=.inr γ) (name : N.name w.tag=.inl (α,β))
    (age : l.face.age N.s=B.x)
    (pos : Z.fromRight B.x=(c₀:Int)) (far : c₀≤Z.stop) :
    Z.ref.saved.right=β.1 ∧ Z.ref.saved.source=some (origin b γ) ∧
    ∃ j, Almanac.ExposedV k.lens Z.ref c₀ B.x B.run.q j none := by
  obtain ⟨j,pic,eq⟩ := Reading.x_long witness b B.run.q Z.data.extra cnt tag name
  rw [age] at pic
  have value := data.packet act
  rw [same,eq] at value
  obtain ⟨x,y⟩ := data.flags (Z:=Z)
  have no : (Sender.long (M:=N) l).inc=none := by rw [Sender.inc,tag];rfl
  rw [same,Reading.from_right cnt name no] at x y
  have := Z.ok.run.small
  have := Z.ok.run.positive
  have bounds : 0<B.run.q ∧ B.run.q≤g.d := by rw [←same];omega
  refine ⟨by rw [value],by rw [value],j,⟨x,y⟩,by omega,by omega,pic,by rw [value],?_,far⟩
  rw [Z.ref_left,←pos,Panel.fromRight,same]

end PanelRead
end
end GSH.Fixture

