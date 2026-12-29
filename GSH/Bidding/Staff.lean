module

public import GSH.Bidding.Limit

@[expose] public section

/-! At a chosen spare, a comparison protecting a nearby
opening is unavoidable when all its witnesses are visible.
The seam uses no pilot. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
namespace Screen
variable {H : Screen (Journal.erase w) L} {vis : Int → Prop} {length source anchor : Nat}
  {cut : Int} {s₀ : Fin n} {X : D.W.Mark} {Y : D.E.Mark}

structure Staffed (H : Screen (Journal.erase w) L)
    (F : Almanac T R s C L (Record D M V b Aux))
    (vis : Int → Prop) (length h source anchor : Nat) (cut : Int)
    (a c : PortRef A M V D b Aux g.d) : Prop where
  target : H.ask a c
  old : ∀ l : PortRef A M V D b Aux g.d, l.Known L (Journal.erase w) → H.sees l.output →
    l.output<a.output → block (F.changed w) a.output≤block (F.changed w) l.output+length
  new : ∀ m : PortRef A M V D b Aux g.d, m.Known L (Journal.erase w) → H.sees m.output →
    c.output<m.output → block (F.changed w) m.output≤block (F.changed w) c.output+length
  prior : H.later a c → F.Prior h w a.output source
  list : H.later a c → ∀ j, F.Prev w a.output j → j=source ∨ vis j
  after : H.earlier a c → F.Ambient h w c.output anchor
  room : H.earlier a c → c.east=none → (s.δ:Int)≤3*(cut-c.dest)

structure Clear (H : Screen t L) (Z : D.E.Coarse B.k)
    (vis : Int → Prop) (source anchor : Nat) (cut : Int) : Prop where
  west : ∃ s₀ X, D.West source cut H.backs s₀ X
  east : ∃ s₀ Y, D.East anchor cut H.fronts (Compass.ray B R.letter t) s₀ Y
  middle : ¬H.middle
  early : ∀ i, ¬ D.atWest cut s.δ (Compass.ray B R.letter t) Z i (H.onWest i)
  late : ∀ i, ¬ D.atEast cut vis i (H.onEast i)

theorem Staffed.decline (ok : Almanac.permitted L w)
    (e : H.Staffed F vis length h source anchor cut a c)
    (free : H.Clear (B:=B) (s:=s) (R:=R) Z vis source anchor cut)
    (space : 10*B.k<s.δ) (k : a.Own c L (Journal.erase w)) :
    ¬ (F.pilots (B:=B) Z h).Qualified length w a.output := by
  intro yes
  obtain ⟨v,past,next,_⟩ := ((F.pilots (B:=B) Z h).actual length ok k).mp yes
  obtain ⟨start,stop⟩ := (F.reports (B:=B) Z h k).mp v
  have seen : check (Journal.erase w) L H.sees a c :=
    fun l g h => ⟨fun lt => past l g lt (e.old l g h lt),
      fun lt => next l g lt (e.new l g h lt)⟩
  by_cases y : H.later a c
  · obtain ⟨s₀,X,w⟩ := free.west
    apply free.late (a.item c)
    apply D.later w (F.start_ready k start (e.prior y) (e.list y))
      (show H.onEast (a.item c) from ⟨a,c,e.target,y,fun l g f => seen l g (.inr f),rfl⟩)
    rintro _ ⟨l,g,f,rfl⟩
    exact (seen l g (.inl f)).1 (H.order _ _ f y.1)
  by_cases z : H.earlier a c
  · obtain ⟨s₀,Y,w⟩ := free.east
    apply free.early (a.item c)
    apply D.earlier w (Int.le_of_lt B.kp) space
      (F.finish_ready Z k stop (e.after z) (e.room z))
      (show H.onWest (a.item c) from ⟨a,c,e.target,z,fun l g f => seen l g (.inl f),rfl⟩)
    rintro _ ⟨l,g,f,rfl⟩
    exact (seen l g (.inr f)).2 (H.order _ _ z.2 f)
  exact free.middle ⟨a,c,e.target,⟨z,y⟩,seen⟩

end Screen
end
end GSH.Bidding
