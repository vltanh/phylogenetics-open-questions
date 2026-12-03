"""Run StrAl vector-score refinement with exact pair-projection acceptance."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from refine import Row, Scoring, prepare_alignment, projected_score, refine


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("--depth",action="append",type=int)
    parser.add_argument("--exact",action="store_true")
    args=parser.parse_args()
    data=json.loads(args.input.read_text())
    names=tuple(data["rows"])
    aligned=[data["rows"][name]["aligned"] for name in names]
    rows=[Row.from_pairs(text.replace("-",""),data["rows"][name].get("pairs",()))
          for name,text in zip(names,aligned)]
    substitution={tuple(sorted((a,b))):Fraction(value) for a,b,value in data.get("substitution",())}
    scoring=Scoring(alpha=Fraction(data.get("alpha",7)),
                    open=Fraction(data.get("open",8)),extend=Fraction(data.get("extend","1/2")),
                    free_ends=data.get("free_ends",True),use_unpaired=data.get("use_unpaired",False),
                    substitution=substitution if "substitution" in data else None)
    start=prepare_alignment(rows,aligned)
    depths=args.depth or [0,1,2,4]
    if args.exact:
        depths=[*depths,1+sum(len(row.letters) for row in rows)]
    splits=[{names.index(name) for name in cut} for cut in data["splits"]] if "splits" in data else None
    result,updates,reports=refine(rows,start,scoring,splits=splits,depths=depths)
    aligned=[""]*len(rows)
    for column in result:
        occupied=dict(column)
        for i,row in enumerate(rows):
            aligned[i]+=row.letters[occupied[i]] if i in occupied else "-"
    print(json.dumps({
        "before":str(projected_score(rows,start,scoring)),
        "after":str(projected_score(rows,result,scoring)),
        "rows":dict(zip(names,aligned)),
        "accepted":[{"split":[names[i] for i in cut],"gain":str(gain)} for cut,gain in updates],
        "final_bounds":[{"split":[names[i] for i in record.rows],
                         "depth":record.depth,"exact_depth":record.exact_depth,
                         "remaining_gain_upper":str(record.upper_gain)} for record in reports],
    },indent=2))


if __name__=="__main__":
    main()
