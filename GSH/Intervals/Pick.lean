module

public import GSH.Intervals.Identify

@[expose] public section

/-! Return the projected interval table and the combined
offset, or no reading if there was no eligible interval. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}
variable {L : Nat} {B B' : Basis A M Y d} {f f' : Frame A M Y d}
variable {area b₀ q : Nat}
variable {k k' : Key A M Y d area b₀}

def pick (f : Key A M Y d area b₀ → Prop) :=
  if h : ∃ k, f k then some h.choose.output else none

def value (L area b₀ q : Nat) (t : Tape A M Y d) (i j : Nat) :=
  pick fun k : Key A M Y d area b₀ => k.fits L q t i j

theorem Source.value_eq (a : Source L area b₀ q t i j u v B) :
    value L area b₀ q t i j =
      some (B.val.payload,(u:Int)-B.val.startTrim.val-i+j-(v+B.val.endTrim.val:Nat)) := by
  obtain ⟨k,y,e⟩ := witness a
  have x := Exists.intro k (p:=fun v => Key.fits v L q t i j) y
  rw [value,pick,dite_eq_left x,Key.same x.choose_spec y,e]

theorem true_source {y : Y} {x : Int} (p : value L area b₀ q t i j=some (y,x)) :
    ∃ u v B, Source L area b₀ q t i j u v B ∧ y=B.val.payload ∧
      x=(u:Int)-B.val.startTrim.val-i+j-(v+B.val.endTrim.val:Nat) := by
  unfold value pick at p
  split at p
  next h =>
    have := h.choose.bounds
    obtain ⟨len,a,u,v,e,f,k⟩ := h.choose_spec
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj p)
    exact ⟨_,_,_,⟨k,a,by omega,by omega,by omega,by omega,len⟩,rfl,by omega⟩
  contradiction

theorem regular (ha : Listed A) (hm : Listed M) (hy : Listed Y) (L area b₀ q : Nat) :
    Arc (value (A:=A) (M:=M) (Y:=Y) (d:=d) L area b₀ q) :=
  (Arc.families (v:=fun t i j (k : Key A M Y d area b₀) => k.fits L q t i j)
    (Key.listed ha hm hy) (fun k => k.regular L q)).map pick

theorem stable {w : A} (h : Smooth w t t' z) (early : j+24*d<z) :
    value L area b₀ q t i j=value L area b₀ q t' i j := by
  apply congrArg pick
  funext k
  exact propext ⟨fun x => Key.transfer x h early,fun x => Key.transfer x h.symm early⟩

end
end GSH.Intervals
