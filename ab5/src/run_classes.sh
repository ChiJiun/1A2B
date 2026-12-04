#!/bin/bash
# usage: run_classes.sh P C K tag "A B g2lo" "A B g2lo" ...   -- budgeted tree search per first-guess class (upper bounds only)
# BUD4/BUD5 are CPU-time budgets in milliseconds per 4-/5-guess node (multiplied by 4 each round); the binary is src/abpc_<P>_<C>s
P=$1; C=$2; K=$3; TAG=$4; shift 4
cd "$(dirname "$0")/.."
for t in "$@"; do set -- $t
  BUD4=${BUD4:-20000} BUD5=${BUD5:-400000} ROUNDS=${ROUNDS:-4} C3BITS=21 ARENA_M=128 ./src/abpc_${P}_${C}s class $1 $2 $K 0 0 ${TL:-3000} $3 99 - out/t${P}${C}/tree_$1A$2B.txt > out/t${P}${C}/class_$1A$2B.log 2>&1
  echo "$TAG class $1A$2B: $(grep RESULT out/t${P}${C}/class_$1A$2B.log | cut -c1-120)"
done
