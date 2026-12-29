module

public import GSH.WideRows.Bound
public import GSH.Late.Assembly

@[expose] public section

/-!
Matching suffixes in true coordinates. Synthetic targets are only
a proof device. They leave the source tape and every possible
row entry unchanged.
-/
set_option autoImplicit false
namespace GSH.WideRows
open GSH.High GSH.Avoider GSH.Scan GSH.Mix.Period GSH.Mix.Runs

variable {A M V : Type} {n k : Nat} {τ t D a b : Int}
    {j s : Family n} {F : Frame n τ k} {Z : Markers A F}
    {T : Action A M V} {f g : Line A} {w : Path} {u : Line A → Int → Prop}

def Pool (T : Action A M V) (Z : Markers A F) (D : Int)
    (u : Line A → Int → Prop) (s : Family n) (r : Piece M s) :=
  ∃ v b, u v b ∧ May T Z D s v b r

def Fits (F : Frame n τ k) (u : Line A → Int → Prop)
    (j : Family n) (f : Line A) (t : Int) :=
  ∀ v b, u v b → ∃ l, F.band j l ∧ Same 0 (30*F.N) v (shift f l) ∧
    b%(F.lev n).L=(t-l)%(F.lev n).L

theorem family (l : List (M × Bool)) (all : ∀ x, x∈l) (hp : Pure F j f) (fit : Fits F u j f t) :
    Small (limit l.length) (Pool T Z D u s) := by
  apply (bounded (T:=T) (Z:=Z) (D:=D) (s:=s) (t:=t) l all hp).smaller
  rintro r ⟨v,b,goal,x,z,e,g,p,src,err,eq,track,align,word⟩
  obtain ⟨y,hy,txt,ar⟩ := fit v b goal
  refine ⟨y,hy,x,z,e,g,p,src,err,?_,track,
    fun i lo hi => (align i lo hi).trans (txt i lo hi),word⟩
  rw [eq,Int.add_emod,Int.add_emod x,ar,←Int.add_emod x,←Int.add_emod]

theorem offset {o : Int}
    (band : ∀ v b, u v b → ∃ l, F.band j (l-o) ∧ Same 0 (30*F.N) v (shift f l) ∧ b=t-l) :
    Fits F u j (shift f o) (t-o) := by
  intro v b hb
  obtain ⟨l,h,sv,eq⟩ := band v b hb
  refine ⟨l-o,h,?_,?_⟩
  · intro i lo hi
    unfold shift
    rw [show o+(l-o+i)=l+i by omega]
    exact sv i lo hi
  rw [show t-o-(l-o)=t-l by omega,eq]

theorem purity (a : Track Z f t w) (_hi : j.late=true)
    (far : (F.lev (j.h.val+1)).B≤3*(w (j.h.val+1)).raw)
    {o : Int} (l : 0≤o) (r : o≤(F.lev (j.h.val+1)).G) :
    Pure F j (shift f o) := by
  have y := F.growth _ j.h.isLt
  have b := a.bounds j.h.val (by omega)
  have read := (a.step _ j.h.isLt).first
  simp only [reading] at read
  rcases F.strong j.h.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have := y.R
  have := Int.mul_nonneg (show 0≤(↑(k^(20*(F.lev (j.h.val+1)).d).toNat : Nat):Int) by omega)
    (Int.le_of_lt (F.dp j.h.isLt))
  have low := (Z j.h.val).band (M:=(F.lev (j.h.val+1)).W+(F.lev (j.h.val+1)).G) (Γ:=(F.lev (j.h.val+1)).G) (R:=(F.lev (j.h.val+1)).R)
    (F.dp j.h.isLt) (by omega) read (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p,v,pos,small,per,same⟩ := low
  exact fun _ => ⟨p,shift v o,pos,small,per.translate _,
    fun i lo hi => same (o+i) (by omega) (by omega)⟩

end GSH.WideRows
