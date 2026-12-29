module

public import GSH.Stages.Domain

@[expose] public section

/-!
A single reader of the staged report. Its preliminary table comes from
Signals.Layout. Its filter table sees only local concrete names and a
domain of external variables specified before building this table.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack Mix.Filters
variable {s k : Nat} {δ : Int} {C D : Type} {d : Domain s δ}

structure Reader (C D : Type) (k : Nat) (d : Domain s δ) where
  G : Signals.Layout C (D × d.Point) δ k
  n : Nat
  rank : G.T → Fin n
  inj : ∀ t u, rank t=rank u → t=u
  g : Nat
  ext : d.Point → Nat
  inj' : ∀ x y, ext x=ext y → x=y
  bound : ∀ x, ext x<2^g

theorem reader (hc : Listed C) (hd : Listed D) (k : Nat) (d : Domain s δ) :
    Nonempty (Reader C D k d) := by
  obtain ⟨G⟩ := Signals.layout hc (hd.prod d.points) (Int.le_of_lt d.pos) k
  obtain ⟨n,r,h⟩ := ranked G.A.listed
  obtain ⟨g,v,i,b⟩ := binary_ranked d.points
  exact ⟨G,n,r,h,g,v,i,b⟩

namespace Reader
variable (b : Reader C D k d)

abbrev T := b.G.T
def loc (t : b.T) := (b.G.aux t).2
def data (t : b.T) := (b.G.aux t).1

def chart : Blueprint b.T d.Point C d.Id (Fin s) b.n b.g δ where
  place := List.finRange s
  full := Count.fin_mem
  box := d.box
  book := d.book
  inside := d.inside
  name := b.G.lab
  claim := b.loc
  tag := fun t => (b.rank t).val
  tag_inj := fun x y h => b.inj x y (Fin.ext h)
  tag_max := fun x => Nat.lt_trans (b.rank x).isLt (Nat.lt_pow_self (by decide))
  ext := b.ext
  ext_inj := b.inj'
  ext_max := b.bound

abbrev F := b.chart.Digit
abbrev table := b.chart.make.names
abbrev V := Vec b.F
abbrev rad (δ : Int) := Mix.Holes.order (radixPart δ)

theorem listed : Listed b.F := by
  obtain ⟨_,h⟩ := listed_small b.G.hc
  obtain ⟨l,_,cover⟩ := b.chart.count h
  exact ⟨l,fun i => cover i trivial⟩

noncomputable def digit (t : b.T) (i : b.F) : Sides (rad δ) where
  L := Role.left (radixPart δ) (b.table.role i t)
  R := Role.right (radixPart δ) (b.table.role i t)
  lb := (b.chart.ordinary d.pos i t).1 _
  rb := (b.chart.ordinary d.pos i t).2.1 _
  good := fun {x y} h g => ((b.chart.ordinary d.pos i t).2.2 _).mp ⟨x,y,h,g,rfl⟩
  full := fun h => ((b.chart.ordinary d.pos i t).2.2 _).mpr h

def L (t : b.T) (x : b.V) := ∀ i, (b.digit t i).L (x i)
def R (t : b.T) (y : b.V) := ∀ i, (b.digit t i).R (y i)

def accepts (l : d.Point) (z : b.V) (a : C) :=
  ∃ w u, b.G.lab w=a ∧ b.table.witness δ l z w u none

open Classical in
noncomputable def screen (l : d.Point) (z : b.V) : Answer C → Answer C
  | none => none
  | some (a,r) => if b.accepts l z r then some (a,r) else none

def veto (x : d.Id) (l : d.Point) (z : b.V) := b.chart.make.reject x l z

variable {b} {u v : b.T} {x y z : b.V} {l : d.Point} {a : C}

theorem split (t : b.T) (z : b.V) (ok : ∀ i, Digit (rad δ) (z i)) :
    ∃ x y, b.L t x ∧ b.R t y ∧ valSum x y=z := by
  let h i := (b.digit t i).full (t:=z i) (ok i)
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec.choose,
    fun i => (h i).choose_spec.choose_spec.1,
    fun i => (h i).choose_spec.choose_spec.2.1,
    funext fun i => (h i).choose_spec.choose_spec.2.2⟩

theorem near_refl (u : b.T) : b.table.near (b.loc u) (b.loc u) := by
  intro i
  exact ⟨0,by have := d.pos; omega,by have := d.pos; omega⟩

theorem fixed (h : b.L u x) (n : b.G.lab u ≠ a) (i : b.F)
    (ok : b.table.designated i (b.loc u) a) : x i=0 := by
  have k : Role.left (radixPart δ) (b.table.role i u) (x i) := h i
  rw [ok u (near_refl u) n] at k
  exact k

theorem accept_same (h : b.L u x) (n : b.G.lab u ≠ a) :
    b.accepts (b.loc u) (valSum x y) a ↔ b.accepts (b.loc u) y a := by
  constructor
  · rintro ⟨w,v,rfl,l,p,q⟩
    refine ⟨w,v,rfl,l,p,fun i j => ?_⟩
    have eq := q i j
    rw [valSum,fixed h n i j,Int.zero_add] at eq
    exact eq
  · rintro ⟨w,v,rfl,l,p,q⟩
    refine ⟨w,v,rfl,l,p,fun i j => ?_⟩
    rw [valSum,fixed h n i j,Int.zero_add]
    exact q i j

theorem screen_same (h : b.L u x) (p : Answer C) (m : omits p (b.G.lab u)) :
    b.screen (b.loc u) (valSum x y) p = b.screen (b.loc u) y p := by
  cases p with
  | none => rfl
  | some t =>
    obtain ⟨a,r⟩ := t
    have n : b.G.lab u≠r := fun eq => (m a).2 (by rw [eq])
    have v := accept_same (y:=y) h n
    simp only [screen]
    split
    · next h => rw [ite_eq_left (v.mp h)]
    · next h => rw [ite_eq_right (fun g => h (v.mpr g))]

theorem screen_omits (p : Answer C) (m : omits p a) :
    omits (b.screen l z p) a := by
  cases p with
  | none => exact m
  | some t =>
    obtain ⟨i,j⟩ := t
    simp only [screen]
    split
    · exact m
    · simp [omits]

theorem screen_none (p : Answer C)
    (no : ∀ w u, ¬b.table.witness δ l z w u none) :
    b.screen l z p=none := by
  cases p with
  | none => rfl
  | some t =>
    obtain ⟨i,j⟩ := t
    have bad : ¬b.accepts l z j := fun ⟨w,u,_,h⟩ => no w u h
    simp [screen,bad]

end Reader
end GSH.Stages
