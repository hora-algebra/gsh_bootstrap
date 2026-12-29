module

public import GSH.Beacon.Decode

@[expose] public section

/-!
Allow a bounded set of fixed lists and a bounded exceptional
set of spares. The exceptional spares need not be known at
either unilateral test.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {B n : Nat}
namespace Channel
variable (D : Channel A B n) {v : D.Raw} {d t r x y k : Int} {a b : A} {s : Fin n}

abbrev Tries := Fin n → D.Raw → Prop

def limited (R : D.Tries) (j k : Nat) :=
  ∃ Q : D.Raw → Prop, Mix.Small Q j ∧
    Mix.Small (fun s => ∃ v, R s v ∧ ¬Q v) k

theorem bound {R : D.Tries} {j l : Nat} {E : Fin n → Prop}
    (h : D.limited R j l) (t : Int)
    (cause : ∀ s, E s → ∃ a b d v, b≠a ∧ D.hitX (t-d) a s ∧ R s v ∧ D.read d v b) :
    Mix.Small E (l+j*B) := by
  obtain ⟨Q,few,lost⟩ := h
  have err := few.bind (r:=fun v s =>
    ∃ a b d, b≠a ∧ D.hitX (t-d) a s ∧ D.read d v b) (fun v _ => D.bad t v)
  apply (lost.or err).implies
  intro s hs
  obtain ⟨a,b,d,v,ne,e,y,g⟩ := cause s hs
  by_cases q : Q v
  · exact Or.inr ⟨v,q,a,b,d,ne,e,g⟩
  · exact Or.inl ⟨v,y,q⟩

theorem reduced {R R' : D.Tries} {j j' l l' : Nat}
    (h : D.limited R j l) (sub : ∀ s v, R' s v → R s v) (a : j≤j') (b : l≤l') :
    D.limited R' j' l' := by
  obtain ⟨Q,few,lost⟩ := h
  refine ⟨Q,few.mono a,(lost.mono b).implies ?_⟩
  rintro s ⟨v,f,g⟩
  exact ⟨v,sub _ _ f,g⟩

def only (v : D.Raw) : D.Tries := fun _ y => y=v

theorem single (v : D.Raw) : D.limited (D.only v) 1 0 :=
  ⟨fun y => y=v,Mix.Small.unique (fun _ _ e d => e.trans d.symm),
    Mix.Small.empty (by rintro _ ⟨_,e,u⟩; exact u e)⟩

def later (h c : Int) (visible : Int → Prop) (v : D.Raw) :=
  D.jump (h-c) v ∨ ∃ r, visible r ∧ D.direct (h-r) v

theorem reveal_later {c h p r : Int} {visible : Int → Prop} {i j : D.Mark}
    (possible : r=p ∨ visible r)
    (hit : D.hitY (c-p) i) (chosen : D.hitY (h-r) j) :
    D.later h c visible j.1 := by
  rcases possible with e|u
  · subst r
    apply Or.inl
    exact D.matchY (i:=i) (by rw [show h-p-(h-c)=c-p by omega];exact hit) chosen
  · exact Or.inr ⟨r,u,j,chosen,rfl⟩

theorem later_bound {p h : Int} {c : Fin n → Int}
    {vis : Fin n → Int → Prop} (sites : Mix.Small (fun r => ∃ s, vis s r) B)
    (labels : ∀ s, ∃ i : D.Mark, D.hitY (c s-p) i ∧ i.2=s) :
    D.limited (fun s => D.later h (c s) (vis s)) (1+B) 2 := by
  have reads := sites.bind (r:=fun r => D.direct (h-r)) (fun _ _ => D.direct_one _)
  rw [Nat.mul_one] at reads
  refine ⟨_,(D.direct_one (h-p)).or reads,(D.displacements (h-p)).implies ?_⟩
  rintro s ⟨v,hv,no⟩
  rcases hv with step|⟨r,hr,e⟩
  · obtain ⟨i,x,eq⟩ := labels s
    refine ⟨i,h-c s,v,eq,?_,step,fun e => no (Or.inl e)⟩
    rw [show h-p-(h-c s)=c s-p by omega]
    exact x
  · exact False.elim (no (Or.inr ⟨r,⟨s,hr⟩,e⟩))

end Channel

end
end GSH.Beacon
