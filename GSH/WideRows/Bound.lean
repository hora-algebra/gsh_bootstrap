module

public import GSH.WideRows.Products

@[expose] public section

/-!
The extension-bit ambiguity only introduces three displacements.
All allowed errors are counted in physical units. The bound does
not grow with the stride, nor with the number of angular tiers.
-/
set_option autoImplicit false
namespace GSH.WideRows
open GSH.High GSH.Avoider GSH.Scan GSH.Mix.Period
variable {A M V : Type} {n k : Nat} {τ t D : Int}
    {j s : Family n} {F : Frame n τ k} {Z : Markers A F}
    {T : Action A M V} {f g : Line A}

def Allowed (D e : Int) :=
  ∃ j ε : Int, -1≤j ∧ j≤1 ∧ -100≤ε ∧ ε≤100 ∧ D*j+ε=e

theorem errors (D : Int) : Small 603 (Allowed D) := by
  have one : Small 3 (fun i : Int => -1≤i ∧ i≤1) := by
    refine ⟨[-1,0,1],Nat.le_refl _,?_⟩
    intro i hi;simp;omega
  have big : Small 201 (fun i : Int => -100≤i ∧ i≤100) := by
    refine ⟨(List.range 201).map (fun i : Nat => (i:Int)-100),by simp,?_⟩
    intro e he
    exact List.mem_map.mpr ⟨(e+100).toNat,List.mem_range.mpr (by omega),by omega⟩
  exact ((one.prod big).image (fun p => D*p.1+p.2)).smaller
    fun e ⟨i,z,a,b,p,q,eq⟩ => ⟨⟨i,z⟩,⟨⟨a,b⟩,⟨p,q⟩⟩,eq⟩

def May (T : Action A M V) (Z : Markers A F) (D : Int) (s : Family n)
    (v : Line A) (b : Int) (r : Piece M s) :=
  ∃ (a t e : Int) (f : Line A) (p : Path),
   Source F s a ∧ Allowed D e ∧ t%(F.lev n).L=(a+b+e)%(F.lev n).L ∧
   Track Z f t p ∧ Same 0 (30*F.N) (shift f a) v ∧ piece T s f p=r

def Rows (T : Action A M V) (Z : Markers A F) (D : Int)
    (j : Family n) (f : Line A) (t : Int) (s : Family n) (r : Piece M s) :=
  ∃ l, F.band j l ∧ May T Z D s (shift f l) (t-l) r

def limit (m : Nat) := 5000*(m*m)

theorem bounded (l : List (M × Bool)) (all : ∀ x, x∈l) (hp : Pure F j f) :
    Small (limit l.length) (Rows T Z D j f t s) := by
  obtain ⟨u,good⟩ := RowBounds.model_exists hp
  let cls := fun c r => ∃ w : Witness Z j f t s, w.code T=c ∧ piece T s w.g w.p=r
  have letters := Small.all l all
  have values := (errors D).prod ((Small.bool.prod Small.bool).prod
    (Small.bool.prod (letters.prod letters)))
  apply Small.weaken (n:=603*(2*2*(2*(l.length*l.length)))) _ (by unfold limit;omega)
  apply values.codes (R:=cls)
  · rintro r ⟨y,b,a,z,e,g,p,v,h,clock,run,full,eq⟩
    let w : Witness Z j f t s := ⟨a,y,e,z,g,p,v,b,clock,run,full⟩
    exact ⟨w.code T,⟨h,⟨trivial,trivial⟩,trivial,trivial,trivial⟩,w,rfl,eq⟩
  · rintro _ _ _ _ _ _ ⟨w,wc,rfl⟩ ⟨v,vc,rfl⟩
    exact w.inject T v hp good (wc.trans vc.symm)

end GSH.WideRows
