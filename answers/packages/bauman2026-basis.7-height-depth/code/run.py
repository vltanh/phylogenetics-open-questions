"""Compute exact Yule height, B1, B2, Sackin and leaf-depth variance moments."""
import argparse
import json

from moments import balance_statistics


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("leaves",type=int)
    args=cli.parse_args()
    names,law,means,cov=balance_statistics(args.leaves)
    print(json.dumps({"statistics":names,"height_law":{h:str(w) for h,w in law.items()},
                      "means":[str(x) for x in means],
                      "covariance":[[str(x) for x in row] for row in cov]},indent=2))


if __name__=="__main__":
    main()
