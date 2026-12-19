import N18.Coupled.Chain

/-! # The edges and knot spacing for interval 3 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

def slab3 : Slab where
  c₀ := 216000
  c₁ := 226000
  S₀ := 976406
  S₁ := 974144
  fits := by
    refine ⟨220700/1000000,975341/1000000,?_⟩
    norm_num [side,Edge.Fits,Exact.read,D]

def line3_1 : Line := ⟨6000,125885,⟨0,30240⟩,131713,⟨0,31640⟩,1774⟩

theorem ends3_1 : line3_1.Ends ⟨0,1500⟩ ⟨6000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_1,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_1 : slab3.initial.Joins line3_1.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_1,Slab.initial,slab3,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_2 : Line := ⟨10000,134087,⟨0,25273⟩,139660,⟨0,26033⟩,5668⟩

theorem ends3_2 : line3_2.Ends ⟨0,2500⟩ ⟨10000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_2,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_2 : line3_1.strand.Joins line3_2.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_2,line3_1,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_3 : Line := ⟨22000,149078,⟨0,20655⟩,153690,⟨0,21908⟩,9735⟩

theorem ends3_3 : line3_3.Ends ⟨0,5500⟩ ⟨22000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_3,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_3 : line3_2.strand.Joins line3_3.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_3,line3_2,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_4 : Line := ⟨50000,166377,⟨0,12750⟩,171191,⟨0,14663⟩,17203⟩

theorem ends3_4 : line3_4.Ends ⟨0,12500⟩ ⟨50000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_4,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_4 : line3_3.strand.Joins line3_4.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_4,line3_3,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_5 : Line := ⟨82000,193392,⟨10346,0⟩,197418,⟨8216,0⟩,23172⟩

theorem ends3_5 : line3_5.Ends ⟨0,20500⟩ ⟨82000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_5,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_5 : line3_4.strand.Joins line3_5.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_5,line3_4,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_6 : Line := ⟨125000,227875,⟨26632,0⟩,232681,⟨27031,0⟩,27483⟩

theorem ends3_6 : line3_6.Ends ⟨0,31250⟩ ⟨125000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_6,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_6 : line3_5.strand.Joins line3_6.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_6,line3_5,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_7 : Line := ⟨165000,282127,⟨36624,0⟩,286875,⟨37012,0⟩,23301⟩

theorem ends3_7 : line3_7.Ends ⟨0,41250⟩ ⟨165000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_7,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_7 : line3_6.strand.Joins line3_7.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_7,line3_6,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_8 : Line := ⟨200000,320816,⟨44733,0⟩,323292,⟨45443,0⟩,18445⟩

theorem ends3_8 : line3_8.Ends ⟨0,50000⟩ ⟨200000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_8,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_8 : line3_7.strand.Joins line3_8.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_8,line3_7,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_9 : Line := ⟨235000,369522,⟨46310,0⟩,373100,⟨47783,0⟩,23883⟩

theorem ends3_9 : line3_9.Ends ⟨0,58750⟩ ⟨191250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_9,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_9 : line3_8.strand.Joins line3_9.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_9,line3_8,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_10 : Line := ⟨275000,418236,⟨48066,0⟩,422819,⟨49709,0⟩,20987⟩

theorem ends3_10 : line3_10.Ends ⟨0,68750⟩ ⟨181250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_10,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_10 : line3_9.strand.Joins line3_10.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_10,line3_9,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_11 : Line := ⟨315000,456615,⟨49509,0⟩,461484,⟨51380,0⟩,18339⟩

theorem ends3_11 : line3_11.Ends ⟨0,78750⟩ ⟨171250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_11,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_11 : line3_10.strand.Joins line3_11.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_11,line3_10,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_12 : Line := ⟨350000,486637,⟨40554,0⟩,495212,⟨48725,0⟩,16715⟩

theorem ends3_12 : line3_12.Ends ⟨0,87500⟩ ⟨162500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_12,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_12 : line3_11.strand.Joins line3_12.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_12,line3_11,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_13 : Line := ⟨385000,519196,⟨7609,0⟩,530362,⟨11798,0⟩,22793⟩

theorem ends3_13 : line3_13.Ends ⟨0,96250⟩ ⟨153750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_13,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_13 : line3_12.strand.Joins line3_13.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_13,line3_12,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_14 : Line := ⟨430000,557645,⟨0,18522⟩,563847,⟨0,4276⟩,22233⟩

theorem ends3_14 : line3_14.Ends ⟨0,107500⟩ ⟨142500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_14,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_14 : line3_13.strand.Joins line3_14.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_14,line3_13,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_15 : Line := ⟨480000,594271,⟨0,33780⟩,600986,⟨0,22990⟩,23662⟩

theorem ends3_15 : line3_15.Ends ⟨0,120000⟩ ⟨130000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_15,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_15 : line3_14.strand.Joins line3_15.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_15,line3_14,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_16 : Line := ⟨535000,630552,⟨0,41917⟩,640291,⟨0,38597⟩,25569⟩

theorem ends3_16 : line3_16.Ends ⟨0,133750⟩ ⟨116250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_16,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_16 : line3_15.strand.Joins line3_16.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_16,line3_15,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_17 : Line := ⟨605000,673047,⟨0,46467⟩,684321,⟨0,46660⟩,31859⟩

theorem ends3_17 : line3_17.Ends ⟨0,151250⟩ ⟨98750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_17,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_17 : line3_16.strand.Joins line3_17.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_17,line3_16,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_18 : Line := ⟨695000,722148,⟨0,44933⟩,732698,⟨0,44854⟩,36695⟩

theorem ends3_18 : line3_18.Ends ⟨0,173750⟩ ⟨76250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_18,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_18 : line3_17.strand.Joins line3_18.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_18,line3_17,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_19 : Line := ⟨800000,775369,⟨0,34763⟩,784902,⟨0,34419⟩,37107⟩

theorem ends3_19 : line3_19.Ends ⟨0,200000⟩ ⟨50000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_19,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_19 : line3_18.strand.Joins line3_19.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_19,line3_18,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_20 : Line := ⟨870000,827776,⟨0,23658⟩,826856,⟨0,23283⟩,30251⟩

theorem ends3_20 : line3_20.Ends ⟨0,130000⟩ ⟨32500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_20,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_20 : line3_19.strand.Joins line3_20.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_20,line3_19,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_21 : Line := ⟨920000,881905,⟨0,15345⟩,880112,⟨0,15126⟩,25628⟩

theorem ends3_21 : line3_21.Ends ⟨0,80000⟩ ⟨20000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_21,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_21 : line3_20.strand.Joins line3_21.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_21,line3_20,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_22 : Line := ⟨956000,924253,⟨0,10560⟩,924637,⟨0,9792⟩,17212⟩

theorem ends3_22 : line3_22.Ends ⟨0,44000⟩ ⟨11000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_22,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_22 : line3_21.strand.Joins line3_22.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_22,line3_21,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_23 : Line := ⟨978000,955273,⟨0,1563⟩,956195,⟨0,1285⟩,13063⟩

theorem ends3_23 : line3_23.Ends ⟨0,22000⟩ ⟨5500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_23,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_23 : line3_22.strand.Joins line3_23.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_23,line3_22,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line3_24 : Line := ⟨992000,979485,⟨72,0⟩,977074,⟨2,0⟩,6016⟩

theorem ends3_24 : line3_24.Ends ⟨0,8000⟩ ⟨2000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line3_24,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins3_24 : line3_23.strand.Joins line3_24.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line3_24,line3_23,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

end
end N18.Coupled
