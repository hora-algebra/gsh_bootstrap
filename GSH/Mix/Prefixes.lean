module

public import GSH.Mix.Aligned

@[expose] public section

/-!
The long prefixes tested at nearby high cuts have a common phased
extension. This fact both controls the extrapolated sparse restriction
and makes the right-phase set common to the terminal list.
-/

set_option autoImplicit false
namespace GSH.Mix.Prefixes
open GSH.Mix.Period GSH.Mix.Residues GSH.Mix.Microscopic

variable {A : Type} {f g h : Int → A}
  {d L x y p q k b B : Int}

structure Word (f : Int → A) (d L x : Int) (g : Int → A) (p : Int) : Prop where
  least : Least p g
  size : p≤d
  agrees : Same x (x+L) f g

theorem unique (a : Word f d L x g p) (c : Word f d L y h q) (long : 4*d≤L)
    (near : x≤y+2*d ∧ y≤x+2*d) : g=h ∧ p=q := by
  have size := a.size
  have size' := c.size
  have eq : g=h := fine_wilf (l:=max x y) (r:=min (x+L) (y+L))
    a.least.1 c.least.1 a.least.2.1 c.least.2.1 (by omega)
    (fun i lo hi => (a.agrees i (by omega) (by omega)).symm.trans
      (c.agrees i (by omega) (by omega)))
  exact ⟨eq,Least.unique (a:=a.least) (b:=c.least) eq⟩

theorem interval {P : Int → Prop} {m : Int} (pos : 0<m)
    (short : ∀ x y, P x → P y → x<y+m) : Small P m.toNat := by
  have nums : Small (fun i : Nat => i<m.toNat) m.toNat :=
    ⟨List.range _,by simp,fun _ h => List.mem_range.mpr h⟩
  apply nums.inverse (fun x => (x%m).toNat)
  · intro x _
    have := Int.emod_lt_of_pos x pos
    omega
  · intro x y hx hy same
    have := Int.emod_nonneg x (Int.ne_of_gt pos)
    have := Int.emod_nonneg y (Int.ne_of_gt pos)
    exact band_unique (by omega) ⟨short x y hx hy,short y x hy hx⟩

variable {Q : (Int → A) → Int → Prop} {S : Int → Prop}

/-- Collect the virtual past markers used by any qualifying right in
this trial window. The union is still spaced. -/
def extrapolated (Q : (Int → A) → Int → Prop) (f : Int → A)
    (d L : Int) (S : Int → Prop) (z : Int) :=
  ∃ x g p, S x ∧ Word f d L x g p ∧ Q g z

theorem spaced (space : ∀ g, Spaced (Q g) B) (long : 4*d≤L)
    (near : ∀ x y, S x → S y → x≤y+2*d) :
    Spaced (extrapolated Q f d L S) B := by
  rintro u v ⟨x,g,p,hx,wx,qx⟩ ⟨y,h,q,hy,wy,qy⟩ lt
  have same := (unique wx wy long ⟨near _ _ hx hy, near _ _ hy hx⟩).1
  subst h
  exact space _ _ _ qx qy lt

def fails (Q : (Int → A) → Int → Prop) (f : Int → A)
    (d L b x : Int) :=
  ∃ g p t, Word f d L x g p ∧ x-3*b≤t ∧ t≤x ∧ Q g t

def PastRule (Q : (Int → A) → Int → Prop) (k : Int) :=
  ∀ f g t, Same (t-k) t f g → Q g t → Q f t

/-- At most k+3b+1 distinct positions can fail the extrapolated
restriction if the actual restriction is already known.
This applies even when there are no real microscopic markers. -/
theorem loss (causal : PastRule Q k) (pk : 0≤k) (pb : 0≤b) (long : 4*d≤L)
    (near : ∀ x y, S x → S y → x≤y+2*d)
    (clear : ∀ x, S x → ∀ t, Q f t → ¬(x-3*b≤t ∧ t≤x)) :
    Small (fun x => S x ∧ fails Q f d L b x) (k+3*b+1).toNat := by
  apply interval (by omega)
  rintro x y ⟨sx,g,p,t,a,l,h,z⟩ ⟨sy,r,q,_,c,_⟩
  have same := (unique a c long ⟨near _ _ sx sy,near _ _ sy sx⟩).1
  subst r
  by_cases small : x<y+(k+3*b+1)
  · exact small
  have margin := near _ _ sx sy
  have dg := a.size
  have pg := a.least.1
  have real := causal f g t
    (fun i lo hi => c.agrees i (by omega) (by omega)) z
  exact False.elim (clear x sx t real ⟨l,h⟩)

end GSH.Mix.Prefixes
