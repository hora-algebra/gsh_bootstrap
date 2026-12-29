module

public import GSH.Bidding.Bridge

@[expose] public section

/-! In particular a pair whose first member is fully on the
left and whose second member is fully on the right cannot need
a separate comparison. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}
variable {ok : Tape.WellFormed L t} {u : Panel K word T t}
namespace Bridge
variable (high : HighOrigin P₀ word data (F.actual t ok) start left right finish source)
    (act : u.Actual data) (active : u.frame.kind≠.passive)
include high

omit high in
theorem enlarge (a₀ : aim F t miss source anchor h j) (e : ¬miss j) :
    (screen F t miss source anchor h).sees j := by
  have := Nat.mul_le_mul_right s.δ (show short h≤spread h by have := scale h;omega)
  rcases a₀ with v|⟨lo,y⟩|⟨lo,y⟩
  · exact (e v).elim
  · exact .inl ⟨lo,show within F t source (spread h) j by unfold within distance at *;omega⟩
  exact .inr ⟨lo,e,show within F t anchor (spread h) j by unfold within distance at *;omega⟩

theorem interleaved (e : RawSlot L t a c) (past : a.output<source) (later : source<c.output) :
    hidden P₀ word data T t left right c.output := by
  rcases e with ⟨_,rfl⟩|k
  · omega
  obtain ⟨u,v,q,_,f,_,cross⟩ := high.record_split k ((before high k.1).mpr past)
    ((separate high k.2.1).mpr later)
  exact ⟨_,q.right,cross,congrArg PortRef.output f⟩

theorem seam
    (e : (screen F t (hidden P₀ word data T t left right) source anchor h).ask a c)
    (x : (screen F t (hidden P₀ word data T t left right) source anchor h).seam a c) :
    hidden P₀ word data T t left right a.output ∨ hidden P₀ word data T t left right c.output := by
  apply Classical.byContradiction
  intro no
  have sa := enlarge e.2.1 (fun k => no (.inl k))
  have sc := enlarge e.2.2 (fun k => no (.inr k))
  rcases sa with old|new <;> rcases sc with f|f
  · exact x.1 ⟨old,f⟩
  · exact no (.inr (interleaved high e.1 old.1 f.1))
  · exact Nat.not_lt_of_ge e.1.ends.2.2 (Nat.lt_trans f.1 new.1)
  exact x.2 ⟨new,f⟩

theorem bilateral
    (pass : (screen F t (hidden P₀ word data T t left right) source anchor h).middle) :
    ∃ a c, (screen F t (hidden P₀ word data T t left right) source anchor h).ask a c ∧
      (hidden P₀ word data T t left right a.output ∨ hidden P₀ word data T t left right c.output) ∧
      Screen.check t L (screen F t (hidden P₀ word data T t left right) source anchor h).sees a c := by
  obtain ⟨a,c,e,x,v⟩ := pass
  exact ⟨a,c,e,seam high e x,v⟩

end Bridge
end
end GSH.Bidding
