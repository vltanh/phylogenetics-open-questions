"""Read numeric positive triplets (a b outgroup) and certify total rank or level."""
import argparse
from density import Triplets

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("-t",type=int,default=2,help="number of pair supports to intersect")
    parser.add_argument("--subset-dp",action="store_true",help="also compute the exponential deletion-order bound")
    args=parser.parse_args()
    with open(args.file) as f:
        raw=[tuple(map(int,line.split())) for line in f if line.strip()]
    labels=sorted({x for t in raw for x in t})
    mapping={x:i for i,x in enumerate(labels)}
    if len(labels)<3:
        parser.error("the file must describe at least three taxa")
    table=Triplets(len(labels),[tuple(mapping[x] for x in row) for row in raw])
    bound,M=table.intersection_bound(args.t)
    print("taxa",len(labels),"maximum intersection",M,"total reticulation lower bound",bound)
    if args.subset_dp:
        deletion=table.deletion_bound()
        bound=max(bound,deletion)
        print("paid-deletion lower bound",deletion)
    if table.prime():
        print("every reduced witness is simple; level lower bound",bound)
    print("exactly reflective",table.reflecting_tree() is not None)
